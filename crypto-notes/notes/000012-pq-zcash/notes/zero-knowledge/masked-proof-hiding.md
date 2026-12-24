# What two masked hash-based proofs hide

A hash-based proof commits to a table that holds the witness, and then shows linear combinations of that table and a few of its encoded columns. To keep the witness private, the prover mixes random masks into the table. How much do the masks hide, and from whom?

We answer this for the wallet proof and the block proof of [the tower design](../systems/tower-specification.md), a shielded ledger that stacks four fixed levels of proof. With true randomness, they hide which witness was used even from a reader with unlimited computation, whatever the hash function. With randomness that a pseudorandom function (PRF) expands from a secret seed, they hide it from bounded readers, and even a cloned prover with a stuck generator shows only which inputs repeat. And with a random oracle that the proved relations do not call, they are zero-knowledge against quantum attackers. For the block proof we need four assumptions about its layout, and a prover that tests each challenge before answering it.

## 1. The idea and the results

### A small case

A prover has committed to a secret vector $\psi$, and wants to show that $\langle\alpha,\psi\rangle=v$, where $\alpha\ne 0$ and $v$ are public. It also commits to a uniform vector $\mu$, the mask. It sends $e=\langle\alpha,\mu\rangle$, receives a challenge $\beta$, and reveals $\chi=\psi+\beta\mu$. The verifier checks $\chi$ against the commitments, which we ignore for now, and checks that

```math
\langle\alpha,\chi\rangle=v+\beta e.
```

If $\beta\ne 0$, then $\chi$ is uniform and the equation fixes $e$. The verifier sees a random solution of its own equation, and learns nothing more. If $\beta=0$, it sees $\psi$ itself. A random challenge is almost never zero, but our challenges come from a hash function, about which we would like to assume nothing. So the prover looks at $\beta$ first, and stops if it is zero. By then it has sent only $e$, which is uniform. Now no way of choosing $\beta$ reveals anything.

The example also contains the simulator. Someone who knows $\beta\ne 0$ in advance can run the prover on $\psi=0$, and send $e-v/\beta$ in place of $e$. The equation holds again, and the messages have the same distribution as before. Under Fiat–Shamir, a simulator arranges to know $\beta$ by programming one answer of the oracle.

The real proofs add a difficulty. Their tables hold bits, while their messages lie in a field of $2^{128}$ elements. A typical message is $\sum_iw_iW_i$, for bits $W_i$ and weights $w_i$ that come from the challenges. Making some of the bits random moves this sum only within the $`\mathbb{F}_2`$-span of their weights, and unless that span is the whole field, part of the witness can show. So the test "$`\beta\ne 0`$" grows into a list of rank tests.

When the tests pass, we can cut the messages into pieces, and give each piece masks that move it over its whole range without moving the earlier pieces. The pieces are then uniform for any table, valid or not. Validity matters to just one remaining field element, so a simulator again has only one message to patch.

That leaves the Merkle digests of the unopened columns. A column $a$ is hashed as the pair $(a+\Theta s,s)$, where $s$ is a fresh 640-bit salt and $\Theta$ is a random public matrix, as in [the page on unlinkable re-proofs](unlinkable-reproofs.md). A 256-bit digest of that pair is almost independent of $a$, for any hash function that does not read $\Theta$.

### The setting

The tower design divides a payment into *groups* of four actions, an action being a spend or an output. Each group has two *wallet proofs*: V for value, membership and history, and S for spend authority. The statement of each is a 32-byte hash, its *item*. V's item covers an *anchor*, which is a past root of the ledger, and V verifies an inner *history proof* about the notes that it spends.

A *block prover* gathers wallet proofs, possibly with copies, into *batches*, and proves the batches in one *block proof*. It marks the wallet proofs that belong to the block as *live*, and the rest are *dead*. Soundness is the subject of the pages on [the tower's inner protocols](../short-proofs/tower-inner-protocols.md) and on [stacking them](../recursion/short-proof-tower.md).

A *format* is a fixed table shape and circuit. Provers *grind*: they search for a nonce that makes some bits of a challenge hash vanish. An *attempt* is one run of a prover, to its end or to a stop.

### The results

We prove two kinds of hiding. *Witness indistinguishability* says that proofs made from two valid inputs for one statement look alike. It does not hide what the statement determines, such as the only preimage of a digest. That takes *zero knowledge*, which says that proofs can be simulated from the statement.

**Main theorem (summary of Theorems 10, 11(a), 14(a) and 15).** An honest prover, which takes least nonces and is a deterministic function of its input and its randomness, makes $N$ attempts with $n$ salted columns each. The adversary sees stops and grinding too. For the block proof, assume (P1)–(P4) of Section 4, and let the prover test its challenges early.

1. **True randomness.** For any hash functions, an unbounded adversary tells two valid inputs for one format and statement apart with advantage at most $\varepsilon=\sqrt{2Nn\delta}$, where $\delta=2^{-384}$.
2. **Seeded randomness.** Let the randomness be expanded from a digest of the whole input and two 256-bit words, a long-lived seed and a fresh word from the system. One of the two is uniform, secret, independent of the inputs and used for nothing else, and the adversary may choose the other. If the two sequences of inputs that are compared differ only in the witnesses and repeat in the same pattern, the bound grows by twice the sum of a PRF advantage and the probability of a collision in the digest.
3. **Zero knowledge.** Let the proof's hash be a random oracle that the relations do not call, with its inputs laid out as in Section 7, and let the adversary query it in superposition. Up to the error in Theorem 14, the attempts can be simulated by programming one point for each. With seeded randomness, the simulator is told which inputs repeat, and the block proof still needs its PRF.
4. **Extraction.** In that model, with each chain bound to its format and statement from the start (Section 8), if the proof has a straight-line extractor, the extractor still works for statements that were never simulated. Its error is taken with the simulator's and the verifier's queries added to the adversary's, and grows by one collision term.

For $2^{40}$ wallet proofs, $`\varepsilon<2^{-163}`$. The price is the true randomness, most of it salts: 4.2 MB for a wallet proof and from 85 MB for a block proof. For $2^{40}$ seeded wallet proofs, our bound on the simulation error reaches 1 at $2^{107}$ quantum queries to the oracle, or $2^{216}$ classical ones. If a seed and a fresh word repeat together, collisions count too, and it reaches 1 at $2^{82.6}$ or $2^{128.5}$. [A script](../../code/zero-knowledge/masked-proof-hiding/digits.py) computes these figures and the other numbers in [our bounds](../../code/zero-knowledge/masked-proof-hiding/digits.out). Throughout this page, we quote a bound by where it reaches 1.

The theorems are about the protocols as written here, and not about the code of our prototype. The prototype runs on seeded randomness, so it can hide only from bounded readers. No circuit of the tower is meant to compute the block proof's hash. Batches do compute the wallet proofs' hash, so zero knowledge of real wallet proofs remains an assumption. Section 9 explains this and the other limits.

## 2. Three tools

All fields have characteristic 2. The fields $F\subset E\subset L\subset K$ have $2^{16}$, $2^{32}$, $2^{64}$ and $q=2^{128}$ elements, and a *word* is an element of $K$ unless we give another width. We write $\mathrm{eq}(r,i)=\prod_j(1+r_j+i_j)$, where $i_j$ are the bits of $i$, so that $\sum_i\mathrm{eq}(r,i)=1$. Throughout, $p=2^{-256}$, $\delta=2^{-384}$, and $N$ counts attempts.

Both proofs commit to a table whose *rows* are polynomials. They are written in a basis $X_0=1,X_1,\ldots$, where $X_c$ has degree $c$ and coefficients in $`\mathbb{F}_2`$. A row's entry at *place* $`c<k`$ is its coefficient of $X_c$. The rows are evaluated at $n$ points $\omega(x)=\sum_jx_jb_j$, for a Cantor basis $b_j$. A *column* holds the values of all rows at one point, and the verifier opens $t$ columns. Entries of rows and columns are *symbols*. Other letters are local to their section.

Until Section 5 we treat both proofs as interactive, and leave out the digests of the table. A prover has an input and *masks* $x$, uniform in a finite abelian group $\Omega$. It sends $m_1$, receives a challenge $c_1$, sends $m_2$, and so on. Opened columns count as messages, and the messages together are the *view*. If we *feed* the prover a vector of challenges fixed in advance, the view is a function of $x$.

The first lemma shows that such a function is uniform, one *piece* $\varphi_i$ at a time.

**Lemma 1 (sweep).** For $i\le s$, let $\varphi_i:\Omega\to V_i$ be a map to a finite set, and let $\Sigma_i\subseteq\Omega$ be a nonempty set of *shifts*. Suppose that for all $x$:

- (a) $\varphi_j(x+\sigma)=\varphi_j(x)$ whenever $`j<i`$ and $\sigma\in\Sigma_i$;
- (b) $\varphi_i(x+\sigma)$ is uniform when $\sigma$ is uniform in $\Sigma_i$.

Then $(\varphi_1,\ldots,\varphi_s)(x)$ is uniform on $\prod_iV_i$ for uniform $x$.

*Proof.* If $\sigma$ is uniform in $\Sigma_i$ and independent of $x$, then $x+\sigma$ is uniform. So by (a), $`(\varphi_{<i},\varphi_i)(x)`$ has the distribution of $`(\varphi_{<i}(x),\varphi_i(x+\sigma))`$. By (b), the last part is uniform given $x$. Induct on $i$. ∎

For us (b) is a rank condition: it holds if $\Sigma_i$ and $V_i$ are groups and $\sigma\mapsto\varphi_i(x+\sigma)-\varphi_i(x)$ is a surjective homomorphism. The pieces need not come in the order of sending, and a piece may depend on the other masks in any nonlinear way that (a) allows.

Real challenges are not fixed in advance. We let them come from an arbitrary *strategy* $`c_i=\Gamma_i(m_{\le i})`$. Hashing the transcript, with a capped search for a nonce, is one strategy. The second lemma says that it is still enough to study fixed challenges, provided that the prover stops as soon as they go bad.

**Lemma 2 (traces).** Let $\mathcal{P}$ be a set of challenge prefixes that is closed under shortening. Take two provers that stop at the first prefix outside $\mathcal{P}$. Suppose that, fed any $`c_{<i}\in\mathcal{P}`$, they give $`m_{\le i}`$ the same distribution. Then their *traces*, meaning all messages up to the end or the stop, have the same distribution against every strategy. This holds jointly with any randomness of the strategy that is independent of the masks. If every prefix in $\mathcal{P}$ extends to a full vector in $\mathcal{P}$, it suffices to check the hypothesis on full vectors.

*Proof.* Fix the strategy's randomness, and a sequence $`m_{\le i}`$. That sequence determines the challenges $`c_{<i}=\Gamma(m_{<i})`$. By induction on rounds, a trace starts with $`m_{\le i}`$ exactly when $`c_{<i}\in\mathcal{P}`$ and the prover fed $`c_{<i}`$ sends $`m_{\le i}`$. This has the same probability for both provers, and $`\Gamma(m_{\le i})`$ decides whether they stop there. For the last claim, $`m_{\le i}`$ depends on no later challenge, so its distribution is a marginal of the distribution under any extension. ∎

Stops, nonces and grinding effort are functions of the trace and the strategy's randomness, so the lemma covers them too.

The third lemma is why the rank tests almost never fail. The weights $\mathrm{eq}(r,i)$ have the same span as the multilinear monomials in $r$. So each new challenge $r_j$ takes their span $U$ to $U+r_jU$, and the span soon fills the field.

**Lemma 3 (spans).** Let $r$ be uniform in $K$, let $U\subseteq K$ be an $`\mathbb{F}_2`$-subspace of dimension $e$, and let $U^{\perp}$ be its annihilator under the trace form $\mathrm{Tr}(xy)$.

- (a) $\dim(U+rU)=2e$, except with probability $2^{2e-128}$.
- (b) The annihilator of $U+rU$ has on average at most $|U^{\perp}|^2/q$ nonzero elements.
- (c) For a vector $r$ of $j\le 5$ uniform challenges, the values $\mathrm{eq}(r,i)$ span $2^j$ dimensions over $`\mathbb{F}_2`$. For 13 challenges, they span $K$. Each of these fails with probability at most $2^{-95.9}$.
- (d) Let $\mathcal{G}$ be an $E$-subspace of the multilinear polynomials over $E$ in 8 variables, of codimension at most 125. For uniform $\eta\in K^8$, we have $`\{h(\eta):h\in\mathcal{G}\}=K`$, except with probability $29.01\cdot 2^{-96}$.

*Proof.* (a) Otherwise $r$ is zero or a ratio of two elements of $U$.

(b) The annihilator is $`\{y\in U^{\perp}:ry\in U^{\perp}\}`$, and $ry$ is uniform when $y\ne 0$.

(c) By (a), five challenges double the dimension up to 32, except with probability $2^{-126}+2^{-124}+2^{-120}+2^{-112}+2^{-96}$. Four stages remain. The dimension goes from 32 to 64 by (a), and then $\dim U^{\perp}$ goes from 64 to at most 48, 16 and 0, by (b) and Markov's inequality. A challenge fails to complete these stages with probability at most $2^{-64}$, $2^{-48}$, $2^{-48}$ and $2^{-96}$. These bounds persist after a failure, since a larger $U$ gives a larger $U+rU$. So five of the last eight challenges would have to fail, which adds $\binom{8}{5}2^{-240}$.

(d) Let $y$ be the last variable. Among the polynomials $h$ in the other seven, let $`\mathcal{G}_0`$ hold those with $h\in\mathcal{G}$, and $`\mathcal{G}_1`$ those with $yh\in\mathcal{G}$. Both have dimension at least 3. Put $\ell=|E|$, so that $q=\ell^4$, and drop factors of $1+2/\ell$. A nonzero $h$ vanishes with probability at most $7\ell^{-4}$, so $i$ independent ones have $E$-dependent values with probability at most $7\ell^{i-5}$.

Let the values of $`\mathcal{G}_0`$ and $`\mathcal{G}_1`$ form spaces of dimensions $a$ and $b$. Failure needs an $E$-hyperplane of $K$ that contains the first space, for which there are $\ell^{3-a}$ choices, and also $y$ times the second, which has probability $\ell^{-b}$. The cases where $\min(a,b)$ is at least 3, exactly 2 and at most 1 contribute $\ell^{-3}$, $14\ell^{-2}\cdot\ell^{-1}$ and $14\ell^{-3}$. ∎

## 3. The wallet proof

The wallet proof commits to its bits in one table, as in the Ligero of [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608). A chain of sumchecks then reduces the relation to one linear claim on the table. Almost every word along the way is sent under a one-time *pad*, which is itself an entry of the table. The verifier cannot remove the pads, but it can keep track of their coefficients, so that the last claim covers the witness and the pads together. That claim is proved much as in the small case.

Hiding uses only two things about the protocol: which messages read which masks, and that honest proofs verify (Lemma 4).

### The relation and the table

V has the shape $(y_0,k,k')=(312,1296,1472)$, and S has $(288,1392,1578)$. Both use $n=51{,}200$ points of $F$, divided into $t=25$ strata.

The witness is an array of bits $W(I,y,j)$. Here $`I<2^{12}`$ numbers hash calls, $`y<y_0`$ the symbols of a call, and $`j<16`$ the bits of a symbol. The array is zero for $I\ge 2(k-32)$. The circuit has four uncommitted layers $`l<4`$, with positions $`i<4096`$ and values $T_l=A_lB_l+C_l$. At $(I,i)$, the values $A_l$, $B_l$ and $C_l$ are $`\mathbb{F}_2`$-linear forms in $W(I)$ and $`T_{l-1}(I)`$, the same forms for all $I$. Position $`i^{*}=4095`$ is *idle*: its forms are zero, and no form or weight reads it.

The calls are tied together at 44 *glue* positions of layer 3, which fall into 16 sets. There $A_3$, $B_3$ and $C_3$ are instead quadratics in a variable $Y$, whose coefficients are $K$-valued linear forms in all the bits. We call $W$ *valid* if:

- $T_3=0$ off the glue positions, and $T_l=0$ at designated *check* positions;
- for each $I$, each of the 16 sets sums to 0 modulo $M(Y)=Y^3+Y+1$;
- eight 64-bit words of call 0 equal the public $`\mathsf{x}_0,\ldots,\mathsf{x}_7`$.

The table has $w=2y_0+20$ rows $f_1,\ldots,f_w$ over $F$, and one more over $L$:

| Rows | What they hold | Masks |
|-|-|-|
| *Data rows* $(u,y)$, for $`u<2`$ and $`y<y_0`$ | $\sum_jW(2c+u,y,j)b_j$ at place $32+c$ | places below 32 |
| Four *ring rows* $(0,y)$, for $`y_0\le y<y_0+4`$ | random bits, indexed and packed as further $W(I,y,j)$, which will mask the words $s_j$ of step 5 | all places |
| Twice eight rows | vectors $\pi,\mu\in K^k$, in an $F$-basis of $K$ | all places |
| $f_0$, over $L$ | $k'$ symbols | all places |

All other bits $W(I,y,j)$ with $`y<320`$ are 0. The pads are $\pi(31),\pi(33),\pi(34),\ldots,\pi(499)$, used in turn. The entry $\pi(32)$ is held back for another job.

### The protocol

The verifier keeps a word $v$, and a vector $\lambda\in K^k$ that is zero off the pads used so far. For an honest prover, $v$ will always be the true value of the current claim plus $\langle\lambda,\pi\rangle$.

In a sumcheck round the claim is $`\sum_{d\in D}\vartheta_dh(d)`$, for a set $D$, weights $\vartheta_d$ of sum 1 and a polynomial $h$. For each nonconstant monomial $x^{\iota}$, the prover sends the coefficient $`h_{\iota}`$ plus the next pad. After the challenge $x$, the verifier adds this word to $v$ with the factor $x^{\iota}+\sum_d\vartheta_dd^{\iota}$, and enters that factor in $\lambda$ at the pad's place. There are two kinds of round.

- A round $Q$ folds the two lowest bits of $I$. It has $`D=\{0,1\}^2`$, and the $\vartheta_d$ are the $\mathrm{eq}$ factors of those bits, which are left out of $h$. The degree is 2 in each variable.
- A round $R(m,\Delta)$ folds the top digit, in base $m$, of an index. It has $`D=\omega(\{0,\ldots,m-1\})`$, fixed weights $\vartheta_d\ne 0$, and degree $\Delta(m-1)$. Secret tables are folded by the Lagrange values $\Lambda_d(x)$ and the public table by $\Lambda_d(x)/\vartheta_d$, and $h$ is the folded sum.

Step 0 tests the encoding of the rows, and steps 1 to 4 walk down the layers. Steps 5 and 6 turn the resulting claim on bits into a claim on symbols, a *ring switch* in the language of [Diamond and Posen](https://eprint.iacr.org/2024/504). Steps 7 and 8 prove that claim.

0. The prover commits. Challenges $\xi_j,\zeta_j\in L$, for $j\le k'-k$, give polynomials $z_i=\sum_j\xi_j\zeta_j^{i-1}X_j$. The prover sends $g=f_0+\sum_iz_if_i$.
1. Challenges give $`r=(r_0,\ldots,r_{11})`$ and weights $U\in K^{4096}$, constant on each glue set. The prover sends $\Phi_0$ and $\Phi_1$, padded, where $\sum_I\mathrm{eq}(r,I)\langle U,T_3(I)\rangle=M(Y)(\Phi_0+Y\Phi_1)$. A challenge $\eta$ is put for $Y$, so the two words have the factors $M(\eta)$ and $\eta M(\eta)$. The weights $J$ on committed bits start at 0.
2. For $l=3,\ldots,0$, the claim is $\sum_I\mathrm{eq}(r,I)[\langle U,T_l(I)\rangle+\langle J(I),W(I)\rangle]$. Six rounds $Q$ fold $I$, in $J$ too, to a new $r$. The prover sets $`A_l(i^{*})`$ to an *idle pad*, the 55th pad from this point. Six rounds $R(4,3)$, which use the 54 before it, fold $i$ with weights $\nu(i)$, and fold $U$ to $\bar{U}$.
3. Still in layer $l$, the prover sends the folded $A_l$, called $a_l$. The verifier must multiply by this word, which is why its pad went in before the folding. After challenges $\varsigma_0,\ldots,\varsigma_5$, the verifier adds $\varsigma_0a_l$ to $v$, and the idle pad gets the factor $`\varsigma_0\nu(i^{*})`$. The weights $(\varsigma_0,\bar{U}a_l,\bar{U})\nu(i)$ on $A_l,B_l,C_l$ are pulled back through the forms, to the new $U$ and to $J$. At the check positions of layer $l-1$, $\varsigma_1\nu(i)$ is added to $U$.
4. At $l=3$, the verifier also adds $`\varsigma_2\varsigma_3^{i_0}\varsigma_4^{i_1}\varsigma_5^{i_2}\mathsf{x}_i`$ to $v$ for each $`i<8`$, and puts the same weight on the matching 64-bit word of call 0. Weights that come from the glue and from these words are divided by $\mathrm{eq}(r,I)$.
5. One round $R(5,2)$ and three $R(4,2)$ fold $y$ with weights $\rho(y)$, and fold $J$ to $J'$. The prover sends $`s_j=\sum_{I,y}\rho(y)\mathrm{eq}(r,I)W(I,y,j)`$ for $`j<16`$, in the clear. Eight challenges give $`\sigma_i=\varsigma_{i\bmod 4}\varsigma_{4+\lfloor i/4\rfloor}`$. The verifier adds $`\langle J',s\rangle+\sum_{i<16}\sigma_i\sum_jb_js_j^{2^i}`$ to $v$.
6. The claim is now $`\sum_{i,y,u,c}\sigma_i(\rho(y)\mathrm{eq}(r,2c+u))^{2^i}f_{u,y}(32+c)`$. Four rounds as in step 5 fold $y$, and one $R(2,2)$ folds $u$. They leave row weights $\gamma(u,y)$, which are products of Lagrange values, and a folded public table $\sigma'$. The claim becomes $\langle\alpha,\psi\rangle$, where $`\psi=\sum\gamma(u,y)f_{u,y}\in K^k`$, $`\alpha(32+c)=\sum_i\sigma'_i\,\mathrm{eq}(r_1\ldots r_{11},c)^{2^i}`$, and $\alpha=0$ below place 32.
7. The prover sends $e_2=\langle\lambda,\psi\rangle$, $e_1=\langle\alpha,\pi\rangle+\langle\lambda,\mu\rangle$ and $e_3=\langle\alpha,\mu\rangle$, and receives a challenge $\beta$. Put $v'=e_2+\beta v+\beta^2e_1+\beta^3e_3$ and $\chi=\psi+\beta\pi+\beta^2\mu$.
8. The prover sends two rounds (12 words), a folded vector ($k/16$ words) and, after another challenge, a packed vector ($k+127$ symbols). All are in the clear, and are functions of $\chi$ and the challenges. Challenges then name one point in each stratum, and those $t$ columns are opened. Five last rounds (30 words) read $g$, the packed vector and the opened columns.

These steps use $2+4(48+54+1)+26+28=468$ pads, four of them idle. We let the view hold all of $\chi$ in place of the words of step 8, since a strategy can compute them. The weights $\lambda$, $\alpha$, $\gamma$, $\rho$ and $\nu$ are functions of the challenges alone. We always have $\lambda(32)=\alpha(31)=0$. We also have $\lambda(31)=M(\eta)\ne 0$, because $M$ is an irreducible cubic and 3 does not divide 128.

The challenges are *good* if $\beta$, $\alpha(32)$ and the four values $`\nu(i^{*})`$ are nonzero, no coordinate of step 4's $r$ is 0 or 1, the challenge before the packed vector lies outside $L$, and two rank conditions hold:

- (R1) The 256 words $`\rho(y_0+j)\,\mathrm{eq}(r,2c)`$, for $`j<4`$ and $`c<64`$, span $K$ over $`\mathbb{F}_2`$.
- (R2) The 16 words $\gamma(0,y)$, for $`y<16`$, span $K$ over $F$.

**Lemma 4 (completeness).** Let no coordinate of step 4's $r$ be 0 or 1. For valid $W$ and all masks, the verifier's $v$ at step 7 equals $v^{\circ}:=\langle\alpha,\psi\rangle+\langle\lambda,\pi\rangle$. Hence $v'=\langle\lambda+\beta\alpha,\chi\rangle$.

*Proof.* We show that $v$ remains the claim plus $\langle\lambda,\pi\rangle$. After step 1 this holds by validity. A round turns the claim $`\sum_d\vartheta_dh(d)=h_0+\sum_{\iota}h_{\iota}\sum_d\vartheta_dd^{\iota}`$ into $h(x)$. Terms that are free of the folded variable sit in $h_0$, and dividing the public table by $\vartheta_d$ makes $\sum_d\vartheta_dh(d)$ the plain sum. The idle pad does not change the claim, because $`U(i^{*})=0`$.

Write a tilde for a folded table. After step 2 the claim is $\bar{U}(a_l\tilde{B}+\tilde{C})+\langle\tilde{J},\tilde{W}\rangle$, and $`a_l=\tilde{A}+\nu(i^{*})\cdot\text{pad}`$. Given $a_l$, both are linear in the forms, and the forms commute with folds over $I$. For the weights that depend on $I$, step 4's division restores the shape of the claim. By validity the added check terms vanish, and step 4 adds the same amount to $v$ and to the claim. No form reads a mask.

In step 5 the old claim $\langle J',s\rangle$ cancels. Squaring is additive and fixes bits, so the new term is the sum in step 6. For the last statement, expand $\langle\lambda+\beta\alpha,\chi\rangle$. ∎

### The view is uniform

As in the small case, a prover who expects the challenge $\beta^{\circ}\ne 0$ can do without a witness. The *patched prover* $`\mathsf{P}^{*}(\beta^{\circ})`$ runs the protocol on the witness $W=0$, with fresh ring rows and masks, with $\Phi_0=\Phi_1=0$ and without checking $W$ or $v^{\circ}$. In place of $e_1$ it sends $e_1+(v+v^{\circ})/\beta^{\circ}$.

**Theorem 5 (the wallet proof's view).** Feed the prover good challenges.

- (a) For every $W$, valid or not, and any $\Phi_0,\Phi_1$ fixed by $W$ and the challenges, these nine pieces are jointly uniform: $s$; $a_3,\ldots,a_0$; the 464 padded words; $e_2$; $e_1$; $e_3$; $\chi$ off place 31; the opened symbols of the data rows, the ring rows and $\pi$; and $g$.
- (b) For valid $W$, the rest of the view is a function of these pieces, the challenges and $\mathsf{x}$.
- (c) If $\beta=\beta^{\circ}$, the view of $`\mathsf{P}^{*}(\beta^{\circ})`$ has the same distribution as the view for a valid $W$.

*Proof.* (a) We apply Lemma 1 to the pieces in the order listed. The words of steps 1 to 6 read the table only through the pads, and through the data and ring rows from place 32 on.

1. Shift the ring rows at places $32,\ldots,95$. Bit $j$ of their symbols moves $s_j$ alone, and moves it over all of $K$ by (R1).
2. Shift the idle pads. Each $a_l$ reads one pad, with the factor $`\nu(i^{*})\ne 0`$.
3. Shift the other pads. A padded word is its own pad plus a value that reads no pads but idle ones.
4. Shift the rows $(0,y)$, $`y<16`$, at place 31. They move $e_2$ over $K$, by (R2) and $\lambda(31)\ne 0$.
5. Shift $\pi(32)$, which moves $e_1$ with the factor $\alpha(32)\ne 0$.
6. Shift $\mu(32)$, which moves $e_3$ in the same way. It fixes $e_1$, since $\lambda(32)=0$.
7. We move $\chi$ by any target $\tau$ off place 31, with shifts $\dot{\mu}$ and $\dot{\pi}(32)$ that fix $e_1$ and $e_3$. Put $\dot{\mu}=\tau/\beta^2$ off places 31 and 32. Choose $\dot{\mu}(32)$ to restore $e_3$, then $\dot{\pi}(32)$ to reach $\tau(32)$, and then $\dot{\mu}(31)$ to restore $e_1$.
8. Shift the rows over $F$ at places below $t\le 31$, taking $\dot{\mu}=(\dot{\psi}+\beta\dot{\pi})/\beta^2$ so that $\chi$ is fixed. At these places $\alpha=\lambda=0$, and $`X_0,\ldots,X_{t-1}`$ interpolate any values at $t$ distinct points.
9. Shift $f_0$, which no earlier piece reads.

(b) The equation of Lemma 4 gives $\chi(31)$, whose coefficient there is $\lambda(31)\ne 0$. Evaluation at an opened point has coefficients in $F$, so it is $K$-linear on the rows over $K$. Hence at an opened point $\mu=(\chi+\psi+\beta\pi)/\beta^2$ and $f_0=g+\sum_iz_if_i$.

(c) Shifts 5 to 9 fix $v$ and $v^{\circ}$, so (a) holds for the patched $e_1$ too. When $\beta=\beta^{\circ}$, the patch makes $v'=\langle\lambda+\beta\alpha,\chi\rangle$, which is all that (b) needed of validity. ∎

So the view can be sampled in the order of sending: draw the pieces uniformly, and fill in $\chi(31)$ and the opened symbols of $\mu$ and $f_0$ by these formulas. Of the shape, the proof uses only $t\le 31$, $k\ge 500$, $16\le y_0\le 316$, and seven bits of $I$.

### Steering toward good challenges

The prover already searches for nonces, so it can search for challenges that are good. To apply Lemma 2, it must also never walk into a dead end, a prefix that no later challenges can make good. The delicate condition is (R1), which depends on challenges drawn many rounds apart. The prover accepts the earlier ones only once it has seen values for the later one that would work.

**The nonce rule.** From $g$ on, the prover hashes each message with a nonce. The *answer* has $\kappa$ grinding bits, where $\kappa$ is fixed for each round, and eight challenges. The prover takes the least nonce below $2^{\kappa+8}$ whose answer *passes*, and stops if there is none. An answer passes if its grinding bits vanish, all eight challenges lie outside $L$, and the following hold.

- (N1) In layer 0, the values $\mathrm{eq}(r_1\ldots r_j,\cdot)$ span $2^j$ dimensions over $`\mathbb{F}_2`$, for $j=1,3,5,6$. At $j=6$, (N2) also holds with each of the answer's six unused challenges, the *samples*, in place of $x$.
- (N2) For the challenge $x$ of the last round of step 5, the products $`\Lambda_d(x)\,\mathrm{eq}(r_1\ldots r_6,c)`$ span $K$ over $`\mathbb{F}_2`$. This search has $\kappa=7$, and its cap is raised to $2^{32}$.
- (N3) For the challenges $x'$ and $x$ of the last two rounds $R(4,2)$ of step 6, the products $`\Lambda_d(x')\Lambda_{d'}(x)`$ span $K$ over $F$.
- (N4) From the draw of $\sigma$ until step 7, one entry of step 6's public weights stays nonzero: the entry at $c=0$ and at digit 0 of all unfolded digits, summed over $i$.

**Lemma 6 (passing challenges).** Passing vectors of challenges are good, and every passing prefix extends to a passing vector. With uniform answers, an attempt stops with probability below $2^{-165}$.

*Proof.* Challenges outside $L$ miss $D$, so all Lagrange and $\mathrm{eq}$ values are nonzero. Since 4 divides $y_0$, the words in (R1) and (R2) are those in (N2) and (N3), times a nonzero factor. The last test (N4) says that $\alpha(32)\ne 0$. So passing vectors are good.

Next we bound the share of challenges that fail, given any passing past.

- The spans in (N1) fail on a share of at most $2^{-63}$, by Lemma 3(a).
- In (N3), $x'$ has degree 8 over $F$, so the $\Lambda_d(x')$ span an $F$-space $\mathcal{U}$ of dimension 4. If $\mathcal{U}+x\mathcal{U}\ne K$, then $x$ is a ratio of two elements of the annihilator of $\mathcal{U}$, and there are about $2^{128-16}$ of those.
- In (N4), the new entry is the sum of $\Lambda_d(x)/\vartheta_d$ times the old entry at digit $d$. This is a nonzero polynomial in $x$ of degree at most 4. At the draw of $\sigma$, the entry has degree 2.
- For the samples, let $\mathcal{U}$ be the span at $j=5$, and map $\tau\in\mathcal{U}^4$ to $\sum_d\tau_d\Lambda_d(x)$. A nonzero $\tau$ maps to zero for at most 3 values of $x$, so the kernel has mean size below 4. The image therefore has dimension at least 96, for all but a share $2^{-31.4}$ of $x$. When it does, (N2) fails for at most $2^{64}$ values of $r_6$, by Lemma 3(b).

So in every search but that of (N2), a share below $2^{-15}$ fails. At (N2), any of the samples would pass. Hence passing prefixes extend.

For the probability of a stop, let $\theta(r_6)$ be the share that fails at (N2). By the last item, $\theta\le 2^{-31.4}+\theta'$, where $\theta'$ counts only the $x$ with a large image and has mean at most $2^{-64}$ over $r_6$. By Markov's inequality for $\theta'$, the event $\theta>1-2^{-17}$ has probability at most $2^{-63.9}$, and in that case six samples all pass with probability at most $(2^{-17})^6=2^{-102}$. Otherwise each of fewer than 80 searches runs out of nonces with probability at most $`\exp(-256(1-2^{-15}))<2^{-369}`$. ∎

Theorem 5 and Lemmas 2 and 6 give what we wanted: **against every strategy, the wallet prover's trace has the same distribution for all valid witnesses of a statement.** The prover's checks on its own work add nothing, since they hold by Lemma 4 or read only the view. Section 7 also uses that $(e_2,e_1,e_3)$ is uniform on $K^3$ given everything before it, both for the prover and for $`\mathsf{P}^{*}(\beta^{\circ})`$ with $\beta^{\circ}\notin L$.

## 4. The block proof

A batch proves that the wallet proofs of 1,024 groups verify, and it hides nothing. The block proof shows that $2^g$ batches verify, and that hidden bits and indices pick out a public list of items and match their anchors to a public table. There are seven formats, for $g=0,\ldots,6$. A constraint checks that V's item is the hash of a listed part and the anchor, and in this section *item* means the listed part.

The statement is the list, the table of anchors, the format, and 32 free bytes of *context*, which the tower design calls a salt and the prototype sets to 0. The input is the batches, the anchors under V's items, the bits that mark live wallet proofs, and the indices into the table.

The plan is as before: padded sumchecks, a ring switch, and a fold with a uniform row. Here the verifier has to multiply padded words, so some pads come in pairs whose product is committed too. And the folded row is proved through further Merkle trees. We describe what the hiding argument needs. Part 1 of [the supplement](masked-proof-hiding-completeness.md) defines steps 1 to 7 in full, and Section 6 of [the tower's inner protocols](../short-proofs/tower-inner-protocols.md) gives them in its own numbering.

### The table and the protocol

The table has 128 rows over $E$ and one row $\pi\in K^k$. Row $\rho$ holds $`f(\rho,c)=\sum_{l<32}\theta_lf_l(\rho,c)`$ at place $c$, where the $f_l$ are bits and $\theta_l$ is a basis with $\theta_0=1$. The places come in *segments* of 256, in this order:

| Places | What $f$ holds there |
|-|-|
| Four segments of *low* places | masks |
| The segments of $2^g$ *clients*, one for each batch | hash calls and words |
| One segment of 192 *pad* places and 64 *ring* places | masks |
| Any others | 0 |

The circuit has *slots* $`i<2^{20}`$, each with four forms $`\mathsf{a}_i,\mathsf{b}_i,\mathsf{c}_i,\mathsf{d}_i`$ that are affine in a client's bits. A constraint says that $`\sum\mathsf{a}_i\mathsf{b}_i+\mathsf{c}_i`$ vanishes over a run of slots. Some slots lie in no run, and hold a live bit times an item or an anchor. The live bits and index bits are also forms $`\mathsf{d}_i`$.

All of $\pi$ is a mask as well. The last masks are the *mask words*, which are the same in all clients: 852 singles, 28 pairs, and one more pair $(r_a,r_b)$. Each pair has a *product word*, enforced by a one-slot constraint, and that of $(r_a,r_b)$ is at slot $i_0$. The singles, the 28 pairs and their products are the forms $`\mathsf{d}_i`$ of 936 *pad slots*.

A padded word is a true word plus a pad. The verifier keeps each value as a public part plus a linear form in the pads, using the product word when it multiplies a padded pair. It cannot check such values directly, so each check becomes a *residual*, the sum of its two sides, which is later shown to vanish. A round sends those coefficients of its polynomial that the claim does not fix, which is two unless we say otherwise.

0. The prover commits. Challenges give 14 out-of-domain points $\eta_j$, and the prover sends a value and a slope for each (defined below), in the clear.
1. Four layers $T_l=A_lB_l+C_l$ check the hash calls. Each takes $26+g$ rounds, then a pair and a word.
2. In each layer $l>0$, 28 words pass a claim down. Every layer keeps a claim on committed bits, which takes 4 words at $l=0$ and $l=3$.
3. A product tree checks the list. Its layer $`j<11+g`$ takes $j$ rounds and a pair.
4. The anchors take 28 words and four more tree layers.
5. The four kept claims are sent anew. One draw of challenges merges constraints, residuals and claims into $`\sum w_i(\mathsf{a}_i\mathsf{b}_i+\mathsf{c}_i)+w'_i\mathsf{d}_i`$, summed over clients and slots.
6. Then $g+20$ rounds of 3 words fold the clients, and fold the slots to a point $\nu$. The prover sends the folded $\mathsf{a}$ and $\mathsf{b}$ in the clear, the folded $\mathsf{c}$ and $\mathsf{d}$, and 15 rounds.
7. Eleven rounds and six values join all the claims. The prover sends $s\in K^{32}$ in the clear, and receives challenges $`\sigma_0,\ldots,\sigma_{31}`$.
8. Seven rounds fold the rows at $z_1,\ldots,z_7$, each with 14 slopes in the clear from the second round on. After another challenge, the prover sends $e_0$, $e_2$ and $`d'_1,\ldots,d'_{14}`$ in the clear. It receives a challenge $z$, which folds $\pi$ in and leaves one row $\chi$, with weights $\alpha''$.
9. Two or three *upper levels*, with unsalted trees, prove the claim on $\chi$. Each sends a root, 6 or 7 values with their slopes, rounds and columns. A last vector, more rounds and the $t$ columns of the table follow, whose points are drawn after the second root. All of this is in the clear.

An input is *valid* if the hash calls are true, the constraints hold, the live items of each type equal the list's as multisets, and each live anchor is the table's entry at its index.

Besides completeness, hiding rests on four assumptions about what each step reads. The prototype's [loader](../../code/short-proofs/short-tower-block/load.c) checks (P1) on the circuit file, and the others are [tested](../../code/short-proofs/short-tower-block/real.out) on sample runs (Part 4 of the supplement).

- (P1) Mask words and product words have places of their own, in no hash call, and no other form reads them.
- (P2) The words of steps 1 to 4 are padded by at most 800 singles and 25 pairs, each used once. The tables that these steps fold cover only calls, items, live bits, anchors and indices, with weights from the challenges and the statement.
- (P3) Among the words of steps 5 to 8 that are not in the clear, the $i$-th is padded by $\pi$ at pad place $`i<138+3g`$. The tables of steps 5 to 7 cover only the clients' segments and the ring places, with weights from the challenges and the words of steps 1 to 4.
- (P4) Step 7 ends in weights $\xi(\rho,c)$, functions of the challenges, with $s_l=\sum\xi f_l$. They vanish at the low and pad places. Step 8 folds the rows of $f$ and of $`\alpha=\sum_{j<32}\sigma_j\xi^{2^j}`$, place by place. Step 9 draws no randomness and, apart from the $t$ columns, reads only $\chi$, $\alpha''$, the challenges and the statement.

At the ring places, $`\xi(\rho,c)=\kappa\,\mathrm{eq}(r',\rho)\,\mathrm{eq}(r'',c)`$, where $r'$ and $r''$ make up 13 separate challenges and $\kappa$ is a product of three more. This term is one of step 7's six values, and is there only to mask $s$.

Step 8 starts from the claim $\langle\alpha,f\rangle$. With $`\zeta_{\rho}=\mathrm{eq}(z_1\ldots z_7,\rho)`$, its seven rounds leave the rows $`\alpha'=\sum_{\rho}\zeta_{\rho}\alpha(\rho,\cdot)`$ and $`\psi=\sum_{\rho}\zeta_{\rho}f(\rho,\cdot)`$. The next challenge adds in the last three residuals, leaving a public $v$ and a form $\lambda$ on the pad places. Then

```math
e_0=\langle\alpha',\psi\rangle,\qquad e_2=\langle\alpha'+\lambda,\psi+\pi\rangle,\qquad\chi=(1+z)\psi+z\pi,\qquad\alpha''=(1+z)\alpha'+z\lambda.
```

Each out-of-domain point $\eta_j$ has 7 row coordinates, then place coordinates, and a last coordinate $`\eta_j^{*}`$. The ninth and tenth place coordinates are constants in $E$, to speed up the prover, and all the others are challenges. Write $h[j]$ for the multilinear extension of a row $h$ at the place coordinates, and $`R_j=(f(\rho,\cdot)[j])_{\rho}`$. The *value* at $\eta_j$ is that of the table $`(1+\eta_j^{*})R_j+\eta_j^{*}\pi[j]`$ at the row coordinates. *Slope* $i$, for $i\le 7$, is its derivative in variable $i$, after $i-1$ folds. After all seven folds, one more word $`d'_j=\psi[j]+\pi[j]`$ gives the derivative in the last coordinate.

The upper levels need no masks of their own, because we can afford to give $\chi$ away. We let the view hold all of $\chi$, the $R_j$, the $\pi[j]$ and the $t$ columns. By (P4), a strategy $\Gamma'$ can compute the real words from this view and pass them to any strategy $\Gamma$. The real trace against $\Gamma$ is then a function of the trace against $\Gamma'$, so what we prove of this view carries over.

### The view is uniform

There are four tests, which read only the challenges.

- (T1) $\mathrm{eq}(\nu,i_0)\ne 0$, and $`z\notin\{0,1\}`$.
- (T2) The pairs $`(\xi(\rho,c),\alpha'(c)\zeta_{\rho})`$, over all rows and ring places, span $K^2$ over $`\mathbb{F}_2`$.
- (T3) The $`\zeta_{\rho}`$ span $K$ over $E$.
- (T4) The map that takes a row $h$, supported on the low places, to its opened values and its values $h[j]$ is onto $E^t\times K^{14}$. Also, no $`\eta_j^{*}`$ is 1.

Repeated opened points count once, while repeated $\eta_j$ fail (T4). The prototype tests surjectivity as the independence, over $K$, of evaluation at the opened points and at the four conjugates of each $\eta_j$. Tensoring with $K$ shows that this is the same test.

**Lemma 7 (completeness).** Assume (P1). For valid input and all masks, $v=\langle\alpha',\psi\rangle+\langle\lambda,\pi\rangle$. Hence $(z+z^2)e_2=\langle\alpha'',\chi\rangle+e_0+zv$.

*Proof.* Part 1 of the supplement proves the first equation. The quadratic $\langle\alpha'+Z(\alpha'+\lambda),\psi+Z(\psi+\pi)\rangle$ has constant term $e_0$ and leading coefficient $e_2$, and its values at 0 and 1 sum to $v$. Evaluate it at $z$. ∎

For $`z^{\circ}\notin\{0,1\}`$, the patched prover $`\mathsf{P}^{*}(z^{\circ})`$ sets all the clients' bits to 0, except for the mask and product words. It runs the protocol on that table without checking it, and sends the $e_2$ that satisfies Lemma 7's second equation at $z=z^{\circ}$.

**Theorem 8 (the block proof's view).** Assume (P1)–(P4), and feed the prover challenges that pass (T1)–(T4).

- (a) For every table of clients' bits, valid or not, these seven pieces are jointly uniform: the words of steps 1 to 4; $(\mathsf{a},\mathsf{b})$; $(s,e_0)$; the padded words of steps 5 to 8; $\chi$ at the pad places; the opened symbols of $f$, with the $R_j$; and $\chi$ elsewhere.
- (b) For valid input, the rest of the view is a function of these pieces, the challenges and the statement.
- (c) If $z=z^{\circ}$, the view of $`\mathsf{P}^{*}(z^{\circ})`$ has the same distribution as the view for a valid input.
- (d) That distribution can be sampled in the order of sending, with no table. The words $`d'_1,\ldots,d'_{14}`$ are uniform given all the words sent before them.

*Proof.* (a) We apply Lemma 1 to the pieces in the order listed.

1. Shift the singles and the 28 pairs. By (P1) and (P2), the true words of steps 1 to 4 read no mask.
2. Shift $(r_a,r_b)$ in all clients. This moves $(\mathsf{a},\mathsf{b})$ by $\mathrm{eq}(\nu,i_0)\ne 0$ times the shift.
3. Shift $f$ at the ring places, which no form reads. The bits $f_l$ move only $s_l$ and $e_0$. By (T2), those with $l>0$ reach any $s_l$, and then those with $l=0$ reach any $(s_0,e_0)$.
4. Shift $\pi$ at the pad places. The true words and $e_0$ do not read $\pi$.
5. Shift $f$ at the pad places, where it has weight 0 in all earlier pieces. A shift $\dot{f}$ moves $\chi$ by $`(1+z)\sum_{\rho}\zeta_{\rho}\dot{f}(\rho,\cdot)`$, which reaches everything by (T1) and (T3).
6. Shift $f$ at the low places, which have weight 0 too. Apply (T4) to each row.
7. Shift $\pi$ off the pad places, which moves $\chi$ with the factor $z\ne 0$.

(b) The formula $\pi=(\chi+(1+z)\psi)/z$ gives the $\pi[j]$ and the opened symbols of $\pi$. Since $v$ and $\lambda$ are public, Lemma 7 gives $e_2$.

(c) The word $e_2$ is not in any piece, and $`\mathsf{P}^{*}`$ computes it as in (b).

(d) Consider the 15 linear forms $\chi[j]$ and $\langle\alpha'',\chi\rangle$. The first 14 are independent on the low places, where $\alpha''=0$. On the ring places $\alpha''=(1+z)\alpha'$, which is not zero, by (T1) and (T2). So all 15 are independent, and the $\pi[j]$ and $e_2$ are uniform given all the pieces but $\chi$. The sampler draws the $R_j$ and $\pi[j]$ first, and computes the values, the slopes and the $`d'_j`$ from them. It draws $e_2$, the words of the first four pieces and the opened symbols of $f$ uniformly, and then $\chi$ subject to the 15 equations. These are public, since $\chi[j]$ is the folded value at $\eta_j$ plus $`(z+\eta_j^{*})d'_j`$.

The value and the seven slopes at $\eta_j$ are independent forms in $R_j$, as one sees by evaluating them on the constant 1 and on the bits of $\rho$. Shifting $\pi[j]$ by $\tau$, and $R_j$ by the constant $`\tau\eta_j^{*}/(1+\eta_j^{*})`$, fixes them all and moves $`d'_j`$ by $`\tau/(1+\eta_j^{*})`$. ∎

### Testing early

It matters when the tests are made. A prover could test late: finish an attempt, discard it if a test fails, and try again. But after a bad challenge it goes on hashing words that may depend on the witness. Under some hash functions, a nonce search can then hang for one witness and not for another.

The *early prover* stops before the first word that a failed test guards, and caps each nonce at the width of its field:

| Before sending | It tests |
|-|-|
| step 0's words | (T4) with $t=0$ |
| $(\mathsf{a},\mathsf{b})$ | $\mathrm{eq}(\nu,i_0)\ne 0$ |
| $s$ | that the $\xi$ at the ring places span $K$ over $`\mathbb{F}_2`$ |
| $e_0$ | (T2) and (T3) |
| anything that reads $\chi$ | $`z\notin\{0,1\}`$ |
| the $t$ columns | (T4) |

It discards the same attempts as the late prover and releases the same bytes, unless the late prover hangs. Theorems 10 and 11 allow any hash function, so they are about the early prover. [The prototype's prover](../../code/short-proofs/short-tower-block/prove.c) is of this kind.

**Proposition 9 (the early prover).**

- (a) Assume (P1)–(P4). Against every strategy, the trace of one attempt of the early prover has the same distribution for all valid inputs of a statement.
- (b) In all seven formats, uniform challenges fail a test with probability below $2^{-87}$. In particular, passing challenges exist.

*Proof.* (a) We check the hypothesis of Lemma 2 on each prefix. Once the columns are sent, it is Theorem 8. From $e_0$ until then, it is Theorem 8 with $t=0$, and with any passing $z$ if $z$ is yet to come. Before $e_0$, we sweep as much of pieces 1 to 4 as has been sent, and then move the $R_j$ and $\pi[j]$ by shifting $f$ and $\pi$ at the low places.

(b) For (T4), fix the opened points, where interpolation reaches any values. There are $t\le 63$ in every format (Part 4 of the supplement). Add the $\eta_j$ in turn. For each, take a low segment on which its two constant coordinates give a nonzero weight. The rows on that segment that the earlier evaluations kill have codimension at most $63+4\cdot 13=115$, so Lemma 3(d) applies, 14 times in all. We also need the coordinates after the tenth, at most 11 of them, and $`\eta_j^{*}`$ to differ from 1. With the 20 coordinates of $\nu$ and the two values of $z$ in (T1), this adds $(14\cdot 12+22)/q=190/q$.

For (T3), a challenge enlarges a proper nonzero $E$-subspace unless it lies in $L$, so five of the seven would have to lie there, which has probability at most $\binom{7}{5}2^{-320}$.

For (T2), on the ring places $\alpha'(c)=\Lambda(\mathrm{eq}(r'',c))$, where $`\Lambda(x)=\sum_j\sigma'_jx^{2^j}`$. Each ratio $`\sigma'_j/\sigma_j`$ is $`\kappa^{2^j}\prod_{i\le 7}(1+z_i+r_i^{\prime\,2^j})`$, so all are nonzero except with probability $(3+7\cdot 32)/q=227/q$. So $\Lambda$ has uniform coefficients, and by Moore's determinant it maps 16 independent monomials of $r''$ to independent uniform words. Pass from $\mathrm{eq}$ values to monomials in both coordinates of the pairs. If they do not span $K^2$, some nonzero form $\mathrm{Tr}(\mu_0x+\mu y)$ kills them all. Provided that the monomials of $z_1,\ldots,z_5$ are independent, a form with $\mu\ne 0$ does so with probability at most $2^{-16\cdot 32}$, and there are $2^{256}$ forms. Three uses of Lemma 3(c) cover the case $\mu=0$, the 16 monomials of $r''$ and the 32 of $z_1,\ldots,z_5$.

The total is $14\cdot 29.01\cdot 2^{-96}+3\cdot 2^{-95.9}$ plus much smaller terms, which is below $410\cdot 2^{-96}$. ∎

The caps on nonces add almost nothing to this.

**Proposition 9(c) (capped nonces).** Let an attempt make at most $n_s$ nonce searches. Suppose that a search with $b$ grinding bits admits at least $2^{b+8}$ nonces, takes the least one whose grinding bits vanish, and reads its challenges from other bits of that answer. An answer includes any long challenges squeezed from it, and a round with no nonce has one answer. Let the answers of each round be independent and uniform, given all earlier rounds. Then some search fails with probability at most $n_s\exp(-256)$. On valid input, the early prover stops with at most this probability plus that of (b).

*Proof.* Given any past, a search fails with probability at most $(1-2^{-b})^{2^{b+8}}\le\exp(-256)$. The choice of nonce reads only grinding bits, so the challenges at the chosen nonce are uniform given the past. We may therefore draw all challenges in advance, even for rounds that are never reached. Every early test follows from (T1)–(T4). So a stop means that a search failed, or that uniform challenges failed one of those four tests. ∎

The block proof has at most 516 rounds, by Appendix A of [the tower's inner protocols](../short-proofs/tower-inner-protocols.md). [Its prover](../../code/short-proofs/short-tower-block/transcript.c) takes least nonces, one per round, in fields of $\lceil b/8\rceil+1$ bytes. So the caps add $`516\exp(-256)<2^{-360}`$, and the probability of a stop stays below $2^{-87}$.

## 5. Any hash, true randomness

So far we have left out the Merkle digests. They depend on every column, opened or not, and a bad hash function could simply copy bits of its input. So both proofs hash a column $a\in K^{m_0}$ of the table as the pair $(a+\Theta s,s)$, with a fresh salt $s\in K^5$. Here $m_0$ is 81 for V, 75 for S and 33 for the block proof. The *key* $\Theta$ is a Hankel matrix (constant along antidiagonals) on $m_0+4$ fresh words, which are sent first. A column's hash also reads its position and, in the block proof, the statement's digest. It never reads the key or the transcript.

For uniform $a$ and $\Theta$, the vectors $a+\Theta s$ are uniform and pairwise independent as $s$ varies. So the $2^{640}$ salts give a fair sample of the hash's inputs, large enough to produce its $2^{256}$ digests in nearly their usual proportions. The mean error, in relative entropy, is at most $\delta=2^{256-640}$.

Theorem 3 of [the page on unlinkable re-proofs](unlinkable-reproofs.md) makes this precise, and Proposition 4 there shows that soundness is kept for every key. The theorem's proof compares an attempt with an *idealized* one, which draws each digest from its marginal distribution, independently of the masks. It then draws the salt uniformly among those that give this digest (among all salts, if none does), so an opened salt depends only on the key, the opened column and its digest. If each column is uniform, the two attempts are within relative entropy $n\delta$, and this adds over attempts (Theorem C.1 there).

**Theorem 10 (true randomness).** Let the masks, key and salts be uniform, and the hash functions arbitrary. For the block proof, here and in Theorems 11 and 14, take the early prover and assume (P1)–(P4). Let the provers take least nonces. An unbounded adversary makes $N$ adaptive requests, each with two valid inputs for one format and statement. Each request is answered by one attempt, with draws of its own, so a retry is another request. A secret bit $b$ picks the input for every attempt, and the adversary sees each attempt's *record*: the key, all digests, the opened salts and the trace. Its advantage is at most $\varepsilon=\sqrt{2Nn\delta}$, where $n$ is the largest number of columns among the formats requested.

*Proof.* Let the prover send $\bot$ after a stop. By Theorem 5, Lemmas 2 and 6 and Proposition 9(a), its messages have the same distribution for both inputs, whatever the challenges. So the records of idealized attempts do not depend on $b$. Each column is uniform and independent of $\Theta$, since place 0 of every row is a mask and $X_0=1$. By Pinsker's inequality, the real records are then within $\sqrt{Nn\delta/2}$ of the idealized ones, for either $b$. Paths, nonces, the upper trees and the prover's final check are functions of the record. ∎

For wallet proofs, $\varepsilon$ is below $2^{-183.6}\sqrt{N}$. Block proofs have $2^{20}$ to $2^{24}$ columns, which gives $2^{-181.5}\sqrt{N}$ to $2^{-179.5}\sqrt{N}$. If each attempt's randomness is only within distance $\varepsilon'$ of uniform, given the past, add $2N\varepsilon'$.

The key and the opened salts take 3.3–3.4 kB of a wallet proof and 3.9–5.6 kB of a block proof, whatever the source of randomness. Each column costs the prover $5m_0$ multiplications in $K$ and 80 more bytes to hash.

An attempt draws 4.2 MB for a wallet proof, and 85 MB to 1.4 GB for a block proof. Deriving the salts down a tree would cut this to 0.2 MB and 1.2–24 MB. The bound then doubles, for an adversary that sees the paths in place of all digests, if the challenges read the trees as Part 5 of [the supplement](masked-proof-hiding-completeness.md) describes.

## 6. Seeded randomness

A practical prover expands a short secret, and must worry about using it twice. In the small case of Section 1, answering two challenges with one mask reveals $\psi+\beta\mu$ and $\psi+\beta'\mu$, and hence $\psi$. The remedy is to derive the randomness from everything that the attempt reads. Barring faults and collisions, two runs then either have unrelated masks or are the same run.

The prototype derives all its draws from a 256-bit long-lived *seed*, a 256-bit *fresh* word from the system, and a digest $\mathrm{dg}(\mathrm{in})$. The input $\mathrm{in}$ holds the format, a digest of the code, the statement and the witness, and a retry takes a new fresh word. The block prover makes that word by hashing the seed with the old one, a further use of the hidden word that the game below does not cover. The wallet's *mask function* is $H(\text{seed},\text{fresh},\mathrm{dg},\text{tag})$, one block of SHAKE128 under tags of its own. The block prover's is BLAKE3's output stream on the same data, and it expands its salts from one more 256-bit draw. We assume determinism:

- (D) An attempt is a function of $\mathrm{in}$ and its draws. It takes least nonces, no threads race, and no fault occurs.

**The game.** There are $u\le N$ *hidden words*, each a seed or a fresh word. They are uniform, never shown and used nowhere else. A request gives the *name* of one of them, a value $o$ for the other word, and two valid inputs that differ at most in the witness, one for each *side*. It is answered as in Theorem 10, and names may repeat. So a clone, a rollback, or a stuck or malicious generator is a repeated seed with a chosen $o$. If the seed is stolen, the fresh word is the hidden one. The *pattern* of side $b$ says which requests agree in the triple $(\text{name},o,\mathrm{in}^b)$.

Let $\mathsf{prf}$ be the sum of the multi-key PRF advantages against the mask function keyed by the seed, the same function keyed by the fresh word and, for the block proof, the salt stream. Each distinguisher runs the game once. Let $\mathsf{col}$ be the probability that two requests with the same name and $o$ have different inputs but one digest, in the game where random functions have replaced these three. It is 0 if no two requests share both name and $o$. We take each of these terms on its worse side.

**Theorem 11 (seeded randomness).** Assume (D).

- (a) If the two sides always have the same pattern, the advantage is at most $\varepsilon+2(\mathsf{prf}+\mathsf{col})$.
- (b) The pattern does leak. If two fixed requests agree on side 0 only, comparing their keys $\Theta$ has advantage at least $1-q^{-37}-\mathsf{prf}-\mathsf{col}$.

*Proof.* (a) Fix $b$, and replace each keyed family in turn by independent random functions. The hidden words are independent, so each reduction can draw the others itself. Next index the functions by $\mathrm{in}$ in place of $\mathrm{dg}(\mathrm{in})$, which changes nothing until a collision. Now a new triple gets uniform draws, and a repeated one repeats its record, by (D). An adversary for Theorem 10 can run this game, since it knows the pattern and can replay records.

(b) Side 0 repeats $\Theta$. After the same replacements, side 1 draws two independent keys of at least 37 words. ∎

So a clone with a stuck generator shows whether two witnesses are equal, and whoever can feed it inputs can test a guess at the witness. Nothing else tells two witnesses of one statement apart.

The game asks a lot of the hidden word. It must have full entropy, and must never serve as another request's $o$. A seed that may be stolen later counts as known from the start. The witness must hold neither the hidden word nor a key that derives it. If the word is itself derived from a key, the proof needs one more PRF replacement, which the theorem does not include. Nor does the game cover a prover that adds the clock to the system's word: if the seed is known and that word repeats, the result is related keys.

## 7. Zero knowledge with one programmed point

The patched prover needs no witness if it knows one challenge in advance, $\beta$ or $z$. So the simulator chooses that challenge, and later writes it into the oracle. The point where it writes depends on words that the masks make uniform, so the adversary is unlikely to have looked there.

Now let the hash $H$ of the transcript and trees be a random function, on which the relations do not depend. It stands for SHAKE128 in wallet proofs, where it also gives the masks and $\mathrm{dg}$, and for BLAKE2b in block proofs. The adversary makes $T$ quantum and $C$ classical queries up to the last attempt, and $T'$ and $C'$ in all. Its quantum queries come in $d$ parallel rounds. These budgets hold on every branch of a run.

### Two lemmas on quantum queries

The first lemma says that changing an oracle on a hard-to-guess set goes unnoticed. It is a form of the one-way-to-hiding theorem of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904).

**Lemma 12 (hidden sets).** Let two runs differ only in the oracles that answer their queries, at step $j$ on a set $`\mathcal{S}_j`$. In the first run, let each point lie in $`\mathcal{S}_j`$ with probability at most $P$, given everything that fixes the state before step $j$. Then the probabilities of any event differ by at most $2\sqrt{dT'P}+C'P$. If the runs may also diverge at some further classical event, add its probability in the first run. Steps at which $`\mathcal{S}_j`$ is always empty need not be counted in $d$, $T'$ and $C'$.

*Proof.* Halt both runs at that further event, or at a classical query in $`\mathcal{S}_j`$, by setting a flag after which the branch makes no more queries. In the first run, such a query has probability at most $C'P$. Fix all draws, and let $w_j$ be the first run's query weight on $`\mathcal{S}_j`$ when step $j$ is a quantum round, which halting only lowers. The final states are unit vectors that differ in norm by at most $\sum_j2\sqrt{w_j}$, and this bounds their trace distance. The means of the $w_j$ sum to at most $T'P$, so Jensen's inequality and Cauchy–Schwarz bound the mean distance by $2\sqrt{dT'P}$. Apply this to "the event occurs with no halt" and to "the event fails with no halt". ∎

The second says that redrawing an oracle at unpredictable points goes unnoticed, even if the points are then revealed. It is a form of the adaptive reprogramming of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361), with the number of points under the square root, as in the bound of [Liao, Ge, Xue and Zhou](https://eprint.iacr.org/2025/1998). A random point has *mass* at most $\mu$ if no value has probability above $\mu$.

**Lemma 13 (resampling).** An algorithm has quantum access to a random function $O$. Up to $N$ times, it names a distribution, fixed by its classical history, and receives a sample $(x,x')$ in which $x$ has mass at most $\mu$. In world 1, $O(x)$ is then drawn afresh, and in world 0 it is not. With $\hat{T}$ queries before the last sample and any number after it, the worlds are within distance $\sqrt{2N\hat{T}\mu}$. If those $\hat{T}$ queries are classical, they are within $N\hat{T}\mu$.

*Proof.* Purify the run, so that all steps are isometries and each point's value is a register that starts in the uniform superposition $\varphi$. At sample $r$, both worlds add a new register in state $\varphi$, and world 1 swaps it with that of $x_r$. In the overlap of the two final states, the new registers are projected onto $\varphi$. This turns swap $r$ into $\Pi_r$, the projector onto $\varphi$ at $x_r$. So the overlap is $\langle\psi|\psi'\rangle$, where $\psi$ is the final state of world 0, and $\psi'$ is the same with the $\Pi_r$ inserted. Writing $\psi_r$ and $`\psi'_r`$ for the states just before $\Pi_r$, we have

```math
1-\langle\psi|\psi'\rangle=\sum_r\langle\psi_r|(1-\Pi_r)|\psi'_r\rangle.
```

Split each of these states according to the set of registers that are orthogonal to $\varphi$. A query touches one register, so the sets have at most $\hat{T}$ points. The sample depends only on the history, so $1-\Pi_r$ leaves a squared norm of at most $\hat{T}\mu$ of either state. Each term of the sum is thus at most $\hat{T}\mu$ in size, and the trace distance is $\sqrt{1-|\langle\psi|\psi'\rangle|^2}\le\sqrt{2N\hat{T}\mu}$. Classically, each $x_r$ has been queried with probability at most $\hat{T}\mu$. ∎

### The simulator

We assume the following layout. The transcript is a *chain* of *steps*, each a query $H(\text{state},\text{words},\text{step number},\text{nonce})$, and 256 bits of each answer are the next state. Step numbers count along the chain from 0, and encodings are injective. Queries outside the chain, including those that squeeze long challenges, have tags of their own. Formats have distinct digests.

The *programmed step* is the one that gives $\beta$ or $z$. In a wallet proof, it absorbs $(e_2,e_1,e_3)$ alone. In a block proof it absorbs no words, and follows a query with another tag that absorbs $`d'_{11},\ldots,d'_{14}`$. A step's *line* is the list of its answers over all nonces. At the programmed step, whether an answer passes depends on that answer alone, and in a block proof only on its grinding bits.

The simulator Sim uses true randomness and keeps a list of writes, and $H'$ is $H$ with these writes. It is told the pattern, and replays repeated requests. On any other request it gets only the format and statement.

1. It draws $`y^{*}`$ uniformly among the answers that pass at the programmed step.
2. It runs $`\mathsf{P}^{*}`$ on $H'$, for the challenge in $`y^{*}`$. If that is a $`z\in\{0,1\}`$, at which the prover will stop, it uses any other.
3. At the programmed step, it drops any older write in the line, finds the least passing nonce, and writes $`y^{*}`$ there.

Sim thus grinds just as a prover does. *Real* is the game of Section 6, with one input per request and the adversary querying $H$. In *Ideal*, Sim answers the requests and the adversary queries $H'$.

**Theorem 14(a) (zero knowledge).** Assume (D). For wallet proofs, with $\hat{T}=T+C+2N$, Real and Ideal differ by at most

```math
2\sqrt{dT'up}+(C'+N)up+\mathsf{col}+\sqrt{2Nn\delta}+2\sqrt{2N\hat{T}\delta}.
```

With no quantum queries, the last term is $2N\hat{T}\delta$. With true randomness, the first three vanish. For block proofs, $\mathsf{prf}$ replaces the first two terms, for distinguishers that run Real, and $2\sqrt{2N\hat{T}p}+2\sqrt{2N\hat{T}p^2}$ replaces the last, with $\hat{T}=T+C+7N$. These distinguishers are given $H$. One that must supply $H$ to a quantum adversary can do so exactly with about $4Q^2$ multiplications in a field that holds the inputs and outputs, for $Q$ queries in all, the provers' included ([K6 of the toolkit](../quantum-proofs/quantum-oracle-kit.md#k6-reductions)), and $\mathsf{prf}$ is then taken at that cost.

*Proof.* We go from Real to Ideal in seven steps, first for wallet proofs.

(1) *Hide the masks.* Let $\mathcal{S}$ be the set of mask queries that hold a hidden word in its own field. Draw random tables $M$, indexed by name, other word, digest and tag, and let the provers read $M$. Let $G$ be $M$ on $\mathcal{S}$, with seed names taking priority, and $H$ elsewhere. Then $G$ is a random function. If the adversary queries $G$, the game is Real until a request's hidden word equals another of its type, or its $o$ equals a hidden seed. If it queries $H$, nothing reads the hidden words, so such a coincidence has probability at most $up$ per request. Lemma 12, with $P=up$, gives the first two terms.

(2) *Index $M$ by the input*, at the cost of $\mathsf{col}$. Each new request now has true randomness. A repeated one is answered from the earlier record, and takes no part in the steps below.

(3) *Idealize the attempts* as in Section 5, for each fixed $H$. This costs $\sqrt{Nn\delta/2}$.

(4) *Make the line fresh.* Let $O$ map (state, words, step number) to lines, for the two programmed step numbers of V and S. One query to $O$ answers one to $H$, if the unused outputs go to registers in uniform superposition. An attempt reads at most two lines, so there are at most $\hat{T}$ queries. At the programmed step, redraw the masks given the trace so far. The digests no longer read the masks, so by Section 3 the point has mass $q^{-3}=\delta$, under a distribution that the history fixes. Lemma 13 puts a fresh line $\mathcal{R}$ there.

(5) *Swap provers.* Draw $\mathcal{R}$ at the start of the attempt. Given it, the current oracle, the key and the digests, the challenges follow a strategy whose $\beta$ is fixed. If $\mathcal{R}$ has no passing nonce, the attempt stops at this step, and we take $\beta$ from an independent passing answer. Apply Lemma 2 to the passing prefixes that hold this $\beta$ or end before it. By Theorem 5(c), the trace of $`\mathsf{P}^{*}(\beta)`$ has exactly the same distribution. The trace determines where $\mathcal{R}$ is written.

(6) *Restore the rest of the line.* A fresh line $\mathcal{R}'$ is still uniform after its first passing entry is replaced by $`y^{*}`$, so make $\mathcal{R}$ in this way. Now only $`y^{*}`$ need be drawn at the start, and the single writes go in a list. The point still has mass $\delta$, so Lemma 13 takes $\mathcal{R}'$ back to the line of $O$.

(7) *Undo (3)*, which reaches Ideal. This is allowed because the columns of $`\mathsf{P}^{*}`$ are uniform, and no column hash is ever written.

For block proofs, step (1) is the PRF step of Theorem 11, with the reductions given $H$. Before (4), we resample the query that absorbs $`d'_{11},\ldots,d'_{14}`$. Here $O$ is $H$ on the inputs with that query's tag and one of its seven step numbers, which an attempt queries at most seven times. We redraw the masks given the words sent so far. The $R_j$ are not sent, so the point has mass $q^{-4}=p^2$ by Theorem 8(d). Its answer is then a fresh draw $y$, which the algorithm of step (4) writes at that point itself. We make this draw the sample of Lemma 13. The line's point consists of the state in $y$ and the step number, so given the history before the draw it has mass $p$. Step (5) uses Theorem 8(c) and Proposition 9(a), whose proof covers $`\mathsf{P}^{*}`$. We then restore the line, with the same sample, and after it that query. Its point still has mass $p^2$, since by Theorem 8(c) the words that $`\mathsf{P}^{*}(z^{\circ})`$ sends before $z$ have the prover's distribution, for each $z^{\circ}$. The seven formats have at most seven programmed step numbers, so an attempt also reads at most seven lines. ∎

Take $N=u=2^{40}$ wallet proofs. The salts contribute less than $2^{-163}$, and programming less than $2^{-106}$ even at $\hat{T}=2^{128}$. The larger terms are the first two, for guessing a hidden word, which reach 1 at $T'=d=2^{107}$ and at $C'=2^{216}$.

For $N=2^{31}$ block proofs, programming contributes about $2^{-79}$ at $\hat{T}=2^{64}$. To size $\mathsf{prf}$, let BLAKE3 be a second random function, and let $d$, $T'$ and $C'$ count the queries to it, the provers' other calls included. Lemma 12 then bounds the advantage against the salt stream, with its $N$ keys, by $2\sqrt{dT'Np}+C'Np+N^2p/2$. This is $2^{-47.5}$ at $T'=d=2^{64}$, and reaches 1 at $T'=d=2^{111.5}$ or $C'=2^{225}$. The mask function adds two bounds of the same form, with $u$ for $N$. The block proof's circuit computes BLAKE3, so this model of it is a further assumption.

If a seed and a fresh word repeat together, $\mathsf{col}$ counts too. A collision of $\mathrm{dg}$ gives one on 256 bits of $H$, and a wallet can hash its whole witness, 128 bytes at a time, in fewer than $2^{14}$ queries ([our prototype](../../code/shared/wallet-proof/tests.out) takes 5,347 for V). So classically $\mathsf{col}\le(C+2^{14}N)^2p/2$, which reaches 1 at $2^{128.5}$. For $Q$ queries of either kind up to the last attempt, Theorem 5.29 of [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305) gives about $40e^2Q^3p$, which reaches 1 at $2^{82.6}$.

### Late and inverse queries

Theorem 14(a) lets every query test a guess against all $u$ hidden words. But after the last attempt, only the points that provers actually used matter. A *late* query has to fill in a digest, and so to choose its target.

**Theorem 14(b) (late queries).** Suppose that at most $m$ names ever share one digest, or else add the probability that more do. For wallet proofs, the first two terms of (a) may be replaced by

```math
4\sqrt{dTup}+(2C+N)up+2\sqrt{dT'mp}+C'mp,
```

where in the first term $d$ need only count the rounds within the budgets $T$ and $C$.

Part 2 of [the supplement](masked-proof-hiding-completeness.md) proves this. If all inputs differ then $m=1$, barring a collision across names. The term $\mathsf{col}$ does not count that event, but the two bounds on $\mathsf{col}$ above cover it. With them, the bound at $m=1$ reaches 1 at $2^{82.6}$ quantum or $2^{128.5}$ classical queries up to the last attempt, even if no name repeats.

Our block proofs do not gain in this way. Their salts are expanded from a bare 256-bit draw, so one guess still tests all $N$ attempts. If the statement's digest is hashed with that draw, a guess tests only the attempts on one statement.

SHAKE128 is built on a permutation that anyone can run backward, which a random function leaves out.

**Theorem 14(c) (inverse queries).** Let $H$ map the $2^{1336}$ one-block inputs to whole Keccak states, and let the adversary also ask, within its budgets of queries, for the least preimage of a state. Let Sim answer such a query at a value that it has written with the point where it wrote it. Let the mask function have at most $2^{16}$ tags, let provers read only 1,024 bits of each of its values, let nonces have 32 bits, and let V and S pass the same answers at the programmed step, with 6 grinding bits. For wallet proofs, (a) holds with $up+N2^{-559}$ in place of $up$, and with its last term replaced by

```math
8\sqrt{dTN\delta'}+5\hat{T}N\delta'+N2^{-264}+(T'+C')N2^{-790},\qquad\delta'=\delta+2^{-1300}.
```

Part 3 of the supplement proves this, and carries the bound to an ideal permutation. It also gives a bound on $\mathsf{col}$ that reaches 1 at $2^{83.9}$ quantum queries, inverse or not, carries (b) over and shows how a reduction answers the queries.

## 8. Extraction beside simulated proofs

A ledger's security proof may need to simulate the honest parties' proofs while it extracts from the adversary's. Could the adversary reuse a programmed point? Sim programs no column digest, and each of its writes sits deep in a chain that is bound to its own statement. A wallet proof's chain starts at the format's digest and absorbs the statement first, and a block proof's starts at a hash of both. To get there from another statement takes a collision.

Let $`\varepsilon_{\mathrm{ks}}`$ be the error of a straight-line extractor, one that does not rewind, against algorithms that query the unprogrammed $H$, in the same ways as the adversary.

**Theorem 15 (extraction).** In Ideal, let Sim answer any statements, true or false. The probability that the adversary's proof is accepted under $H'$, for a pair (format, statement) that was never simulated, and that extraction fails, is at most $`\varepsilon_{\mathrm{ks}}+\mathsf{col}'`$. Here $\mathsf{col}'$ is the probability that two inputs among those that Sim and the verifier query have values under $H$ that agree on the 256 bits of a state, or that one has there the digest of V or of S, two constants fixed independently of $H$. Both terms are taken at the adversary's $T'$ and $C'$ queries, plus the verifier's, and Sim's at the caps of its searches.

*Proof.* The adversary and Sim form one algorithm on $H$, since a query to $H'$ takes one query to $H$ and a look at a classical list. Inverse queries, under Sim's rule in Part 3 of the supplement, are served in the same way. If the verifier reads no written point, it accepts under $H$ too, and the extractor applies.

Otherwise, take the first written point on the verifier's chain, and pair that chain with the one that wrote the point. The writer may itself have read a written point at an earlier step. If so, that point came from another format, since a format writes at only one step number. Replace the pair by the writer and the chain that wrote the first such point. The step number at which the pair meets falls each time, so we reach two chains on different (format, statement) that meet, and read only $H$ before they do. Walking back from the meeting gives a collision, or ends at step 0 with equal inputs. For two wallet proofs that is impossible, and otherwise the hash that starts a block proof's chain collides or equals a format's digest. ∎

If the extractor moves the distribution of the algorithm's output by some distance, that distance is added to the bound. For an extractor that looks up inverse queries in an exact record, Lemma 2 of [the page on stacking](../recursion/short-proof-tower.md) bounds it by $2^{-129.5}$ for each query of any party, or $2^{-49.5}$ at $2^{80}$ queries, and by $2^{-264}$ for each query if none is quantum. A record of bounded cost adds the distance of Lemma 5 there.

The proof lets V and S share tags. Simulated statements have to be excluded, because a proof is malleable in its last nonces.

The theorem extracts from one of the adversary's proofs, at the end of the run. The same argument covers many, if $`\varepsilon_{\mathrm{ks}}`$ is the probability that extraction fails on any of them and all their verifiers' queries are counted. Classically it also covers extracting while Sim still answers, by an extractor that reads only the queries made so far, as in Lemma 9 of [the end-to-end analysis](../systems/tower-design-end-to-end.md). Against quantum attackers, that needs an extractor whose error covers measuring during the run, as in Theorem 1 of [the page on stacking](../recursion/short-proof-tower.md).

Counting the grinding, both proofs have a soundness error of at most $2^{-132}$ per round. With an ideal hash, $`\varepsilon_{\mathrm{ks}}`$ is then about $c2^{-132}+c^2p/2$ for $c$ classical queries, which reaches 1 at $2^{128.4}$, by Theorem 5 of [the inner protocols](../short-proofs/tower-inner-protocols.md) for wallet proofs and Theorem 1 of [the page on stacking](../recursion/short-proof-tower.md) for block proofs. Adding the birthday bound for $\mathsf{col}'$ lowers this only to $2^{127.9}$. Beside $2^{80}$ classical queries, $`\varepsilon_{\mathrm{ks}}`$ [reaches 1](../../code/recursion/short-proof-tower/level_bits.out) at $2^{64.9}$ quantum ones. For block proofs this is the same theorem, and for wallet proofs it is Theorem 1 of [graded towers](../recursion/graded-proof-towers.md), under its hypotheses, counting only queries and extracting at the end of the run.

Sim's capped searches take fewer than $2^{33}$ queries per wallet proof and, at [the grinding bits of its rounds](../../code/systems/proof-tower-machine-checks/rounds.out), fewer than $2^{37}$ per block proof. So $2^{40}$ simulated wallet proofs and $2^{31}$ simulated block proofs fit in the budget of $2^{80}$. The bound on collisions in Section 7 puts $\mathsf{col}'$ below $2^{-7}$ there, even if all $2^{80}$ queries are quantum.

The round error rests on Theorems 1 to 3 of [the page on polynomial multipliers](../short-proofs/reed-solomon-polynomial-multipliers.md) and Theorem 1 of [the page on folded openings](../short-proofs/folded-tower-openings.md). Applied directly, published coding bounds give the same wallet proofs a weaker guarantee, 37 to 39 bits per round (Section 6 of the latter).

## 9. Late readers, duties and limits

### Readers who come later

A chain is recorded for good, so [privacy has to hold against later readers](../../goals.md#r19), who may have a quantum computer. The Pedersen commitments that Zcash uses for values hide even from an unbounded reader, so we consider such a reader too. In our bounds, work done after the last proof enters only through $T'$, $C'$, $d$ and $\mathsf{prf}$.

With true randomness, and without inverse queries, the terms that contain them vanish. An unbounded reader tells witnesses apart with advantage at most $\varepsilon$, for any hash. With a random oracle, zero knowledge survives even if the reader is later given all of $H'$. If the simulator must also answer inverse queries, our bound for wallet proofs still grows with late work (Theorem 14(c)). For an ideal permutation, it reaches 1 at $2^{130}$ quantum queries (Part 3 of [the supplement](masked-proof-hiding-completeness.md)).

With seeded randomness, hiding lasts only against bounded readers. For an ideal hash, an unbounded one finds the seed, the fresh word and $\mathrm{dg}$ from $\Theta$, and so has all the masks. Against a quantum reader of wallet proofs, the late term of Theorem 14(b) reaches 1 at $2^{127}/\sqrt{m}$ queries, where (a) gave $2^{107}$ for $2^{40}$ hidden words. For block proofs, or a real hash, the guarantee is $\mathsf{prf}$ at the reader's budget. And anyone who learns both the seed and the fresh word can test a guessed witness at once.

### Whose masks protect what

Batches and block proofs are functions of the wallet proofs, the anchors that wallets hand over, and the block prover's own choices. So for two witnesses with the same anchor, Theorem 11 for wallet proofs covers whatever any block prover derives. If the block prover is honest, its masks also stand between the wallet proofs and readers of the chain. They alone hide which copies, batches, dead wallet proofs and anchors it used, and a verifier cannot test them.

Witness indistinguishability hides nothing that an item determines. To say that a proof shows only its statement, we need Theorem 14, and then the random-oracle heuristic. For those who read only the chain, the theorem needs just one oracle beside its other hypotheses, the block proof's BLAKE2b. This requires that no circuit computes it. The circuits are designed that way, and we assume it of the prototype's circuit file.

The model fits wallet proofs poorly. A batch proves their real Keccak calls, so it would refuse a simulated proof with its programmed answer. And V's history proof proves calls to the TurboSHAKE128 of [Bertoni et al.](https://eprint.iacr.org/2023/342), whose twelve rounds are rounds of the wallet proof's own hash. So zero knowledge of real wallet proofs is an assumption. Theorem 8 of [the page on history proofs](../sets/pruned-epoch-nonspend.md) rests on it, since a history proof is part of V's witness.

### What the ledger and the prover must do

The verifier accepts any context and any order of the list, so a statement could itself carry a secret. So the ledger must derive the order, the table of anchors, the format and the context from the chain's data, and must admit no bare wallet proofs beside block proofs. Otherwise the theorems say nothing about it.

Of a prover's timing, the theorems cover only grinding and stops. They leave out witness generation, refusals of invalid inputs, and the block prover's branches and memory addresses, which depend on its bits, indices and batches, and in the prototype on 64 bits of its fresh word. A prover's memory holds the pads, and must stay secret.

Faults break (D). If our prover runs twice on the same draws, and a fault changes an early challenge in one run, the masks can cancel as in Section 6. This is the differential fault attack that [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) describe for deterministic lattice signatures.

## 10. Experiments, Lean and related work

**Experiments.** We scaled both protocols down to $\mathrm{GF}(2^{16})$, where distributions can be compared exactly. On the challenges that we drew, two witnesses and $`\mathsf{P}^{*}`$ gave the same distribution, and most variants that drop masks, reuse a pad or fail a test leaked. At full size, the wallet proof's linear shifts and the tests (T2)–(T4) held on every draw. The programs are in [the code folder](../../code/zero-knowledge/masked-proof-hiding/README.md). In the prototypes of both proofs, flipping single masks moves only the words that the proofs allow (Part 4 of [the supplement](masked-proof-hiding-completeness.md)).

**Lean.** [The Lean folder](../../lean/zero-knowledge/masked-proof-hiding/README.md) proves Lemmas 1 to 4, 6, 12 and 13. It proves Theorems 10, 11, 14 and 15 for any protocol that meets stated hypotheses. That includes the bound of 14(c), by another argument, in the model with inverse queries, while the step to an ideal permutation is on paper. In the formalization, quantum adversaries have finite dimension. Through forms of Theorems 5 and 8, it then applies Theorems 10, 11(a) and 14(a) to both proofs, and 14(b) and (c) to the wallet proof, with $`\mathsf{P}^{*}`$ on the zero table as the simulator's prover. The wallet proof is transcribed from this page, and the block proof makes two queries per round, where the prototype makes one.

The layout of hash inputs, the extractor and two finite checks of the block proof's circuit are hypotheses. The wallet proof's step 8 and the block proof's upper levels are arbitrary functions, and cost is counted in oracle queries. For both proofs, small circuits in tables of the real sizes meet all the hypotheses on the layout and the circuit, with two valid inputs for a statement that the zero table does not satisfy. Variants without the test, the key or an unpredictable point lose the games. Part 6 of the supplement has the details, and describes classical proofs for the tower's written-out verifiers.

**Related work.** Our masked rows follow Ligero (Section 3). [Frigo and shelat](https://eprint.iacr.org/2024/2010) run padded sumchecks over it, and [Dalal, Hemo, Rabinovich and Rothblum](https://eprint.iacr.org/2026/683) give a compiler of this kind for hash-based multilinear proofs. [Xie et al.](https://eprint.iacr.org/2019/317) mask layer values, [Chiesa, Fenzi and Weissenberg](https://eprint.iacr.org/2026/391) mask code switching, and [Diamond](https://eprint.iacr.org/2025/1015) builds a zero-knowledge commitment over binary fields. Lemmas 1 and 2 are folklore.

Section 6 is closest to [Abdolmaleki et al.](https://eprint.iacr.org/2026/1036), who protect a prover from resets with a PRF of the statement and witness. [Canetti, Goldreich, Goldwasser and Micali](https://eprint.iacr.org/1999/022) introduce resettable zero knowledge and build resettable witness-indistinguishable proofs. For encryption under repeated randomness, [Yilek](https://eprint.iacr.org/2009/474) asks both sides of the game to have the same pattern of equalities, as we do. [Bellare and Tackmann](https://eprint.iacr.org/2016/290) combine a seed with a nonce so that an attacker must compromise both, and [Aranha, Orlandi, Takahashi and Zaverucha](https://eprint.iacr.org/2019/956) study such hedging under faults.

[Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) and [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) show that compiling an oracle proof with Merkle trees keeps its zero knowledge. [Ganesh et al.](https://eprint.iacr.org/2021/511) keep extraction by programming only late challenges, and [Dao and Grubbs](https://eprint.iacr.org/2023/494) and [Campanelli, Faonio and Russo](https://eprint.iacr.org/2024/1551) by programming just one, as we do. For quantum attackers, [Jaeger](https://eprint.iacr.org/2024/797) derives reprogramming from one-way to hiding, and [Huang et al.](https://eprint.iacr.org/2026/146) prove zero knowledge for sponge transcripts.
