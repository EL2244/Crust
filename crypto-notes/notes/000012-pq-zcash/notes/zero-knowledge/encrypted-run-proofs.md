# Private delegated proving from relaxed proofs of encrypted computation

From [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, we take the goal that [proving can be hired out](../../goals.md#r4). An ordinary hired prover sees the witness, which is just what a payer wants to hide. Can a single server do the work without seeing it?

Homomorphic encryption suggests a way, in three messages.

1. The client sends its statement and witness, encrypted.
2. The server evaluates the relation under encryption. It returns an encryption of the statement and of the *verdict*, the bit that says whether the relation holds. It adds an *evaluation proof*, which shows that this ciphertext was computed correctly.
3. The client verifies that proof, and only then decrypts. It proves that the ciphertext decrypts to its statement and to a verdict of true.

Together with a one-time proof that the client's keys are well formed, the two proofs convince anyone, and the client never evaluates the relation. The order in the last step matters. A client that decrypted whatever it was sent, and then either answered or fell silent, could be made to tell the server one bit about the witness, of the server's choosing.

The expensive part is the evaluation proof. We make it cheaper by proving less: the server shows only that each operation added a bounded amount of noise, and shows this for thousands of operations at once. That suits wide, shallow circuits. A spend is too deep for it at our parameters, since ring degree $2^{15}$ allows our chains at most 18 levels, and a spend that is checked bit by bit needs 20 for an exact verdict alone.

## The idea

Homomorphic evaluation is mostly sums and products modulo primes, which a sumcheck proves cheaply. The trouble is rounding. Each multiplication also splits a value into digits, and ends with a division that discards a remainder. The usual proof commits to every digit and remainder, and checks that each is in range.

Here is a small case. Work modulo a million, and divide $t=123{,}456$ by 1,000. The server claims the quotient $c=123$, which leaves the remainder $t-1000c=456$. Every other claim leaves a remainder too. The claim 124 leaves $-544$, and in a ciphertext would mean only a little more noise. The claim 500 leaves $-376{,}544$. So all that needs proving is that $t-1000c$ is congruent to something *short*.

Now take 5,000 divisions, and let the server commit to the quotients alone. The verifier asks for a random sum of the values $t-1000c$, which leaves out each term with probability 1/2 and otherwise gives it a random sign. We call such a sum a *fold*. The server shows that the fold is congruent to something short. If one remainder is very long, then the sum with it and the sum without it cannot both be short, so the server is caught at least half the time. Range checks on 128 folds thus replace those on 5,000 remainders, and no single remainder is ever committed.

The price is precision. An honest fold is about 50 times as long as one remainder, and a test that allows for this must also let through a single remainder of that length. Folds therefore bound each remainder only up to a factor $S$, the *slack*. Our test of shortness is itself loose, and the analysis loses a little more, which brings $S$ to about 1,600 in this case. Another kind of fold, which needs fewer repetitions, has a slack of about 90,000 on only 500 divisions.

For the digits the slack matters little. Their noise is divided by a *special modulus*, which we enlarge once for the whole computation. But a remainder goes straight into the noise of the result, so every level of multiplications would need about $\log_2 S$ more bits of modulus, which is 10.6 to 16.5.

So we split each remainder in two. The low part is so small that even $S$ times it is harmless, and we leave it to the folds. The server commits to the top 14 to 20 bits, and we bound those tightly.

The tight bound builds on the loose one. A real remainder is a polynomial modulo $X^n+1$, and the top bits of its coefficients form another. What matters for noise is the largest value of this second polynomial at a complex root of $X^n+1$. The sum of the fourth powers of its absolute values there bounds the largest quite well. That sum is an integer, a *trace*, and a sumcheck can compute it modulo an auxiliary modulus. The sum might wrap around, but the folds' loose bound rules this out once that modulus has 149 to 196 bits. The top bits are committed modulo it, so they take about ten times their own width. In return, the remainders cost each level only 3.2 to 4.2 more bits than they would with no proof.

## What it gives, and where it stops

Theorem 1 says that the evaluation proof is sound, and that what it proves is enough. For all keys and inputs within given bounds, the output ciphertext holds the right value with bounded noise.

Theorem 2 covers the three messages. A client and server who collude cannot prove a statement without knowing a witness. A malicious server, even one that replays requests, learns only the verdicts, the true statements and which requests repeat. It does know which sessions belong to one key, and even a verdict can betray a secret if the server supplied part of the witness (Section F).

Our proofs cover classical attackers, in the random-oracle model, and take the errors and costs of the underlying hash-based proof tools as hypotheses. Privacy also rests on Ring-LWE with circular security, and on symmetric primitives. A public proof that is short, or that cannot be linked to the client's other proofs, needs a further proof wrapped around it, and there [extraction is assumed](../../07-recursion.md).

Operations can share a fold when they use the same evaluation key at the same level. For chains of 14 and of 7 products, we estimate that the server takes 5.6 and 7.2 times as long as evaluation alone with 500 operations per key and level, and 4.8 and 6.0 times with 5,000. The usual proof, with range checks on every digit and remainder, takes 27 to 29 times by the same estimate. These ratios come from [a cost model](../../code/zero-knowledge/encrypted-run-proofs/cost_model.py) of the protocol of Theorem 1, fed by timed kernels and a sketch of its generic argument (Section G). It prices bare chains of products, and leaves out removing the client's pad (Section E), the wrapping and the steps that form a verdict. We also sketch a variant that commits to the digits and pools 256 operations under different clients' keys, at 12 to 14 times.

The main limit is depth, since we do not treat bootstrapping. Merely combining the bit-by-bit checks of a spend into one exact verdict takes 20 levels or more. Narrow computations, such as hash chains, have little to fold and gain nothing, and the ratios above need jobs of minutes to an hour on one key. The client's one-time proof about its keys is a generic one, and is not in these figures. And its proof in each session takes 125 million cycles or more in [our hash-based wallet proof](../short-proofs/blake3-leaf-proof.md) (Section G), which is more than proving a spend directly.

## Related work

[Cascudo et al.](https://eprint.iacr.org/2025/286) relax the statement that is proved about key switching and rescaling, and prove it with range checks. Our statement is relaxed in the same spirit. The folds follow the amortized proof of [Baum et al.](https://eprint.iacr.org/2018/560), which [de Castro and Lee](https://eprint.iacr.org/2024/341) use, without zero knowledge, to verify a server. That a random sum with a long term is long at least half the time is Lemma 2.3 of [Baum and Lyubashevsky](https://eprint.iacr.org/2017/759). [Gentry, Halevi and Lyubashevsky](https://eprint.iacr.org/2021/1397) and [Lyubashevsky, Nguyen and Plançon](https://eprint.iacr.org/2022/284) use such a loose test to rule out wraparound, so that one modular equation gives the Euclidean norm exactly. [Kuriyama, Lai, Osadnik and Tucci](https://eprint.iacr.org/2025/2124) sharpen a loose norm bound with a trace of squares, and our test does the same with higher powers.

Pairing homomorphic encryption with a succinct proof of evaluation is an old idea, discussed by [Bitansky, Canetti, Chiesa and Tromer](https://eprint.iacr.org/2011/443). [Manulis and Nguyen](https://eprint.iacr.org/2024/202) and [Walter](https://eprint.iacr.org/2024/1207) define the security that comes from verifying before decrypting, and [Huang, Li, Mao and Zhang](https://eprint.iacr.org/2024/1764) and [Huth, Joux and Santato](https://eprint.iacr.org/2025/700) give constructions. Other provers for homomorphic evaluation, several of them for bootstrapping, are those of [Atapoor, Baghery, Pereira and Spiessens](https://eprint.iacr.org/2024/032), [Liu et al.](https://eprint.iacr.org/2025/261), [Wei et al.](https://eprint.iacr.org/2025/719), [Zhou et al.](https://eprint.iacr.org/2025/770), [Tremblay Thibault, Walter and Zhang](https://eprint.iacr.org/2026/027), and [Deo and Tremblay Thibault](https://eprint.iacr.org/2026/1127). [Peshawaria, Liu, Fisch and Tromer](https://eprint.iacr.org/2025/2285) instead run the prover itself under encryption.

Our [private proving with no proof to the client](private-server-proving.md) takes another route. There the client does not verify the server, but has to check its own witness.

## A. Ring, runs and items

We use the leveled encryption of [Brakerski, Gentry and Vaikuntanathan](https://eprint.iacr.org/2011/277) (BGV), with the special modulus of [Gentry, Halevi and Smart](https://eprint.iacr.org/2012/099). Our aim is to restate "this operation was done well enough" as "this value has a short preimage under a linear map", because claims of that kind can be folded.

### The ring

Let $n\ge 2$ be a power of two, $\mathcal{R}=\mathbb{Z}[X]/(X^n+1)$ and $`\mathcal{R}_t=\mathcal{R}/t\mathcal{R}`$. With $\zeta=e^{i\pi/n}$, the *embeddings* of $a\in\mathcal{R}$ are $\sigma_m(a)=a(\zeta^{2m+1})$ for $`0\le m<n`$. We measure noise by the *canonical norm* $|a|=\max_m|\sigma_m(a)|$, and a tuple by its largest entry. We also use the norms $\Vert a\Vert_1$, $\Vert a\Vert_2$ and $`\Vert a\Vert_{\infty}`$ of the coefficient vector, and the conjugate $\bar{a}=a(X^{-1})$. The security parameter is $\lambda$.

**Fact A.1 (norms).** The norm $|\cdot|$ is subadditive, submultiplicative and fixed by automorphisms, and $|X|=1$. Also

```math
\Vert a\Vert_{\infty}\le\Vert a\Vert_2\le|a|\le\frac{\Vert a\Vert_{\infty}}{\sin(\pi/2n)},\qquad\Vert ab\Vert_{\infty}\le\Vert a\Vert_2|b|,\qquad\Vert ab\Vert_{\infty}\le\Vert a\Vert_{\infty}\Vert b\Vert_1.
```

*Proof.* Each $\sigma_m$ is a ring map, and automorphisms permute them. Parseval's identity $\sum_m|\sigma_m(a)|^2=n\Vert a\Vert_2^2$ gives $\Vert a\Vert_2\le|a|$. A coefficient of $ab$ is a signed inner product of the coefficient vectors, so Cauchy–Schwarz and Hölder give the last two bounds. Finally, $`|\sigma_m(a)|\le\Vert a\Vert_{\infty}\sum_{i<n}|\cos(\pi i(2m+1)/n-\phi)|`$ for some angle $\phi$. Since $|\cos|$ has period $\pi$ and $2m+1$ is odd, the angles can be moved to $n$ consecutive multiples of $\pi/n$ in a window where the cosine is nonnegative. The sum is then at most $`|\sum_{i<n}\zeta^i|=1/\sin(\pi/2n)`$. ∎

There are four moduli: the plaintext modulus $p$, the top ciphertext modulus $`Q_{\top}`$, the special modulus $P$, and an auxiliary modulus $Q_0$ for the traces. The first is prime and the others are squarefree. All their primes are distinct and congruent to 1 modulo $2n$.

For each such prime $t$, fix $`\omega_t\in\mathbb{F}_t`$ of order $2n$. The *row* of $a$ modulo $t$ is its number-theoretic transform, $\hat{a}[m]=a(\omega_t^{2m+1})$ for $`0\le m<n`$. The map $a\mapsto\hat{a}$ is a ring isomorphism from $`\mathcal{R}_t`$ to $`\mathbb{F}_t^n`$, so rows multiply entry by entry. A *word* is one entry of a row, about 30 bits at our parameters. The entries of a plaintext's row modulo $p$ are its *slots*.

### Ciphertexts and keys

A ciphertext is a pair $`c=(c_0,c_1)\in\mathcal{R}_Q^2`$ with $`Q\mid Q_{\top}`$. Its *phase* under a secret $s\in\mathcal{R}$ is $c_0-c_1s$. It *carries* the plaintext $`\mu\in\mathcal{R}_p`$ with bound $B$ if some $f\in\mathcal{R}$ has

```math
f\equiv c_0-c_1s\pmod{Q},\qquad f\equiv\mu\pmod{p},\qquad|f|\le B.
```

We call $f$ a *lift* of the phase. If $`B<Q/2`$, then $f$ is the centered phase and decryption returns $\mu$. A lift modulo $Q$ is also a lift modulo every divisor of $Q$.

Multiplying two ciphertexts, or permuting the slots of one, leaves a term under the wrong secret $s'$, and a key switch removes it. A *gadget* is a vector $g\in\mathbb{Z}^D$, such as the powers of a radix. A *key* from $s'$ to $s$ with noise $E\in\mathcal{R}^D$ is a pair $K=(K_0,K_1)$ of vectors with

```math
K_0-K_1s\equiv Pgs'+pE\pmod{PQ_{\top}}.
```

It stays a key modulo $PQ$ for every $`Q\mid Q_{\top}`$. We mostly use the *residue gadget*, which splits $`Q_{\top}=Q_1\cdots Q_D`$ and takes $g_i$ to be 1 modulo $Q_i$ and 0 modulo the other factors.

### Runs

An *operation* has a level $Q=Q'q$, where $q=1$ is allowed, and a key from $s'$ to $s$. It turns a triple $`(b_0,b_1,a)\in\mathcal{R}_Q^3`$, with phase $b_0-b_1s+as'$, into a ciphertext $`c\in\mathcal{R}_{Q'}^2`$ under $s$. An honest server splits $a$ into short *digits* $z\in\mathcal{R}^D$ and multiplies them by the key. It then divides by $qP$, after subtracting $p$ times a short *remainder* $\Gamma_j$ that makes the division exact. Here and below, $j$ runs over $`\{0,1\}`$:

```math
\langle g,z\rangle\equiv a\pmod{Q},\qquad qPc_j\equiv Pb_j+\langle K_j,z\rangle-p\Gamma_j\pmod{PQ}.
```

A *run* has input ciphertexts, plaintext constants and an ordered list of $M$ operations. A *fixed constant* is an element $\pi\in\mathcal{R}$ of known norm. A *lifted constant* brings in data that change from run to run. The verifier knows only the slots of some $`\delta\in\mathcal{R}_p`$, and the server supplies a $`\pi\in\mathcal{R}_{Q_{\top}}`$ to stand for it.

The inputs and the outputs of earlier operations are the *stored* ciphertexts. A *linear form* at level $Q$ is $U=(\pi_0,0)+\sum_i\pi_ic^{(i)}\bmod Q$, for constants $\pi_i$ and stored ciphertexts whose moduli are multiples of $Q$. An operation's triple is made from linear forms in one of four ways.

- *Product:* $`\sum_i(U_0^iV_0^i,\ U_0^iV_1^i+U_1^iV_0^i,\ U_1^iV_1^i)`$, with $s'=s^2$.
- *Automorphism* $\psi$: $(\psi(U_0),0,-\psi(U_1))$, with $s'=\psi(s)$.
- *Rescale:* $(U_0,U_1,0)$. This needs no key, so $D=0$ and $P$ is replaced by 1.
- *Last switch:* $(U_0,0,-U_1)$, with a key from $s$ to an *output key* $s_0$. This is the final operation, and its output $`c^{*}\in\mathcal{R}_{q_0}^2`$ is what the client decrypts.

The *value* of a stored ciphertext is the element of $`\mathcal{R}_p`$ that it ought to carry. An input's value is its plaintext, a fixed constant's is $\pi\bmod p$, and a lifted constant's is $\delta$. Linear forms, products and automorphisms act on values, and an operation multiplies the value of its triple by $q^{-1}$. A run is thus a polynomial map, defined on all inputs.

### Items

The two congruences of an operation are linear in $z$ and $\Gamma_j$. So they say that a tuple computed from the ciphertexts, which we call an *item*, is the image of a short tuple under a linear map.

A *type* of item is an $\mathcal{R}$-linear map $\Psi$ from tuples $w$ over $\mathcal{R}$ to a product of rings $`\mathcal{R}_t`$. It comes with a *size* $`\mathrm{sz}(w)=\max_{\bullet}|w_{\bullet}|/B_{\bullet}`$, where the fixed $`B_{\bullet}>0`$ set the scale of each component. Let $N(y)$ be the least size of a preimage of $y$, or $\infty$ if there is none. Adding and scaling preimages gives

```math
N(y\pm y')\le N(y)+N(y'),\qquad N(vy)\le|v|N(y)\quad\text{for nonzero }v\in\mathcal{R}.
```

Each type has an integer $T\ge 1$, which splits a remainder as $\Gamma_j=r_j+Tu_j$, into a low part and top bits. We also fix $`\theta\in\{1,2\}`$, which is a unit modulo all our primes. One kind of fold shows only that *twice* an item has a short preimage, so we divide our items by $\theta$ beforehand. There are four kinds of item.

A *keyed* item is the plain case. Besides the operation's output, the server supplies extra data $`\rho_j\in\mathcal{R}_{Q_0}`$, which fix the top bits. The map and the item are

```math
\Psi_K(z,r,u)=\big(\langle g,z\rangle\bmod Q;\ \ \langle K_j,z\rangle-p(r_j+Tu_j)\bmod PQ;\ \ u_j\bmod Q_0\big),
```

```math
y=\big(a/\theta;\ \ (qPc_j-Pb_j)/\theta;\ \ \rho_j\big).
```

The item is well defined, because $b_j$ is known modulo $Q$ and $c_j$ modulo $Q'$.

A *key-free* item moves the key from the map into the item, so that operations with different keys can be folded together. It uses the residue gadget, and its extra data also hold the digits, as $`Z\in\mathcal{R}_{PQ}^D`$. Modulo a prime of $Q_i$ we define $Z_i$ to be $a/\theta$, and its other residues are free. The map and the item are

```math
\Psi^{\circ}(z,r,u)=\big(z\bmod PQ;\ \ p(r_j+Tu_j)\bmod PQ;\ \ u_j\bmod Q_0\big),
```

```math
y^{\circ}=\big(Z;\ \ \langle K_j,Z\rangle-(qPc_j-Pb_j)/\theta;\ \ \rho_j\big).
```

A *lift* item says that a lifted constant $\pi$ and its value $\delta$ come from one short element. Its map is $`\Psi^{\ell}(z)=(z\bmod Q_{\top};\ z\bmod p)`$, its size is $|z|/B_d$, and the item is $`(\pi/\theta;\ \delta/\theta)`$.

The *direct* item belongs to the last switch, which happens once and gets ordinary range checks. It has the form of a keyed item with $P=1$, $\theta=1$ and no $u$, so $`y=(a;\ qc_j^{*}-b_j)`$. Its gadget is the powers of a radix $`\Delta_{*}`$, and its key is defined only modulo its level $Q=q_0q$. A preimage $(z,r)$ is *in range* if $`\Vert z\Vert_{\infty}\le\Delta_{*}/2`$ and $`\Vert r\Vert_{\infty}\le q/2`$.

**Lemma A.2 (key-free items suffice).** A preimage of $\theta y^{\circ}$ under $\Psi^{\circ}$ is a preimage of $\theta y$ under $\Psi_K$.

*Proof.* We have $z\equiv\theta Z\pmod{PQ}$. Modulo a prime of $Q$ that divides $Q_i$, this gives $\langle g,z\rangle\equiv\theta Z_i\equiv a$. Also $p(r_j+Tu_j)\equiv\langle K_j,z\rangle-(qPc_j-Pb_j)$ and $u_j\equiv\theta\rho_j$. ∎

### Good statements

Fix a real slack $S$ and, for each type, a tighter bound $\beta$ for the top bits, with $0\le\beta\le SB_u$. The item $y$ of an operation is *fine* if $\theta y$ has a preimage of size at most $S$ with $|u_j|\le\beta$. A lift item is fine if $N(\theta y)\le S$, and the direct item is fine if it has a preimage in range.

A *statement* of the evaluation proof consists of the run, the keys, the input ciphertexts, the fixed constants, the values $\delta$ and the output $`c^{*}`$. It is *good* if some choice of intermediate outputs, lifted constants and extra data makes every item fine. This is all that the server will prove, and it mentions no secret.

## B. Five lemmas

### A fine item adds little noise

The usual noise analysis of BGV never asks how the digits and remainders were found. Any short ones will do.

**Lemma 1 (phase).** Let $y$ be the keyed item of an operation, let $(z,r,u)$ be a preimage of $\theta y$ under $\Psi_K$, and put $\Gamma_j=r_j+Tu_j$. Let $f\equiv b_0-b_1s+as'\pmod{Q}$. Then some $f'\equiv c_0-c_1s\pmod{Q'}$ has

```math
qPf'=Pf+p(\langle E,z\rangle-\Gamma_0+\Gamma_1s),\qquad qf'\equiv f\pmod{p}.
```

If the preimage shows that the item is fine, and $|E|\le B_E$ and $|s|\le B_s$, then

```math
|f'|\le\frac{|f|}{q}+\nu_{\mathrm{op}},\qquad\nu_{\mathrm{op}}=\frac{p\,\big(DB_E\,SB_z+(T\beta+SB_r)(1+B_s)\big)}{qP}.
```

For the direct item, with a preimage in range, $\Vert s_0\Vert_1\le A_0$ and $`|E|\le B_E^{*}`$,

```math
\Vert f'\Vert_{\infty}\le\frac{|f|}{q}+p\Big(\frac{D\sqrt{n}\,\Delta_{*}B_E^{*}}{2q}+\frac{1+A_0}{2}\Big).
```

*Proof.* Modulo $PQ$ we have $qPc_j\equiv Pb_j+\langle K_j,z\rangle-p\Gamma_j$. By the key equation,

```math
qP(c_0-c_1s)\equiv P(b_0-b_1s)+P\langle g,z\rangle s'+p\langle E,z\rangle-p\Gamma_0+p\Gamma_1s.
```

Since $P\langle g,z\rangle\equiv Pa$, the right side is congruent to $W_1=Pf+p(\langle E,z\rangle-\Gamma_0+\Gamma_1s)$. Fix representatives of the $c_j$ in $\mathcal{R}$. Then $W_1=qP(c_0-c_1s)+qPQ'y'$ for some $y'\in\mathcal{R}$, and we put $f'=c_0-c_1s+Q'y'$. Modulo $p$ we have $P(qf'-f)\equiv 0$, and $P$ is a unit. The two bounds follow from Fact A.1, the second with $`\Vert z_i\Vert_2\le\sqrt{n}\Delta_{*}/2`$. ∎

The slack appears twice in $`\nu_{\mathrm{op}}`$. We cancel it in $SB_z/P$ by enlarging $P$. We cancel it in $SB_r/qP$ by taking $T=\lceil qP/8S\rceil$, since $B_r$ will be proportional to $T$. This needs $qP\ge 8S$, even for a rescale, and leaves about $\log_2 8S$ top bits of each coefficient for $\rho_j$ to hold. What remains at every level is mainly $T\beta/qP$, which is why $\beta$ has to be tight.

### A short fold means short items

We use two kinds of challenge. Ternary ones are those of our small case. Monomials have a much smaller error per fold, so that at our parameters 16 folds do the work of 128. They cost more slack, and they bound only $2y$. [Baum and Lyubashevsky](https://eprint.iacr.org/2017/759) credit monomial challenges to Benhamouda, Camenisch, Krenn, Lyubashevsky and Neven (2014), and [Albrecht and Lai](https://eprint.iacr.org/2021/202) study challenge sets of this kind.

**Lemma 2 (fold).** Let $`y_1,\ldots,y_{M_0}`$ be items of one type, let $\varphi>0$, and let the $\alpha_i$ be independent challenges.

1. *Monomial.* Let $h\mid n$, and let $\alpha_i$ be uniform on $`\{X^{cn/h}:0\le c<2h\}`$. If $N(2y_i)>2h\varphi$ for some $i$, then $\Pr[N(\sum_i\alpha_iy_i)\le\varphi]\le 1/2h$.
2. *Ternary.* Let $\alpha_i$ be $-1,0,1$ with probabilities $1/4,1/2,1/4$. If $N(y_i)>2\varphi$ for some $i$, then $\Pr[N(\sum_i\alpha_iy_i)\le\varphi]\le 1/2$.

*Proof.* Fix all challenges but $\alpha_i$. If two values $\alpha\ne\alpha'$ pass, then subtracting the two folds gives $N((\alpha-\alpha')y_i)\le 2\varphi$.

(1) The difference of two monomials divides 2, with a short cofactor. Put $\xi=X^{n/h}$, so that $\xi^h=-1$, and write $\alpha-\alpha'=\pm\xi^b(1-\xi^c)$ with $`0<c<2h`$. Let $c=2^ec'$ with $c'$ odd, and $h'=h/2^e\ge 1$. Then $(\xi^c)^{h'}=-1$, so $`(1-\xi^c)\sum_{l<h'}\xi^{cl}=2`$. Thus $v(\alpha-\alpha')=2$ for some $v$ with $|v|\le h$, and $N(2y_i)\le 2h\varphi$, a contradiction. So at most one value passes.

(2) The value 0 and a value $\pm 1$ cannot both pass. So the passing values lie in $`\{0\}`$ or in $`\{1,-1\}`$. ∎

The folds could themselves be shown to be short by a *second fold*, since the proof uses only the two inequalities for $N$, and $y\mapsto N(2y)$ satisfies them too. The slacks then multiply, and each monomial fold brings its own factor of 2, so two of them bound $4y_i$.

**Remark 3 (buckets).** Each fold costs the server another addition per item. One might instead add each item to a constant number of sums, or *buckets*, assigned by a bipartite graph. [Cramer, Damgård, Xing and Yuan](https://eprint.iacr.org/2016/681) use such a graph, with a degree that grows with the security parameter. If the graph expands and all but a small fraction $\eta$ of the items are short, then short buckets force the rest to be short as well. But that hypothesis has to be checked by opening about $\lambda/\eta$ single items. Let each item join $D_0$ buckets, with $\lambda$ items in a bucket. The $\eta M_0$ exceptions must meet nearly $D_0\eta M_0$ distinct buckets, and there are only $D_0M_0/\lambda$, so $\eta$ is about $1/\lambda$ or less. That opens some $\lambda^2$ items, more than our batches hold. A random graph may also fail to expand, and we know no efficient test for that. So the protocol uses folds.

### A trace makes a loose bound tight

The verifier wants to know about the complex embeddings of $u$, but a sumcheck can reach only its rows. The trace connects them, because it can be computed from either. The fourth powers of our parameters are the case $k=2$.

**Lemma 4 (trace).** Let $k\ge 1$, $|u|\le B$, $Q_0>2nB^{2k}$ and $0\le\beta\le B$. Let an integer $\tau\in[0,2\beta^{2k}]$ satisfy

```math
\tau\equiv\sum_m\big(\hat{u}[m]\,\hat{u}[n-1-m]\big)^k
```

modulo every prime of $Q_0$. Then $\tau=\sum_m|\sigma_m(u)|^{2k}$ and $|u|\le\beta$.

*Proof.* For $`0<i<n`$, the element $\zeta^{2i}\ne 1$ is an $n$-th root of unity, so $\sum_m\zeta^{(2m+1)i}=0$, and likewise for $\omega_t$. Hence an $a\in\mathcal{R}$ with constant coefficient $a_0$ has $\sum_m\sigma_m(a)=na_0\equiv\sum_m\hat{a}[m]$. Take $a=(u\bar{u})^k$, so that $\sigma_m(a)=|\sigma_m(u)|^{2k}$. The row of $\bar{u}$ is $\hat{u}[n-1-m]$, because $-(2m+1)\equiv 2(n-1-m)+1\pmod{2n}$. So $\tau\equiv na_0\pmod{Q_0}$. Both lie in $[0,Q_0)$, so they are equal. The conjugate embeddings $m$ and $n-1-m$ are distinct and have the same absolute value, so $2|u|^{2k}\le\tau$. ∎

We call this check of $\tau$ the *trace test*.

### An honest server passes

The bounds $`B_{\bullet}`$ and $\beta$ should be as small as an honest server can meet, for every key and input. So the server rounds at random, and its own randomness makes the terms cancel. A *random lift* of a residue $x\in[0,\Delta)$ modulo $\Delta$ is $x-\Delta$ with probability $x/\Delta$, and $x$ otherwise, so it has mean zero. A ring element is lifted coefficient by coefficient, independently. We take these probabilities to be sampled exactly.

The server performs an operation as follows, with the residue gadget.

1. It lets $z_i$ be a random lift of $a/\theta$ modulo $\gcd(Q_i,Q)$. With any representatives of $K_j$ and of $`\tilde{b}_j\equiv b_j/\theta`$, it puts $`t_j=P\tilde{b}_j+\langle K_j,z\rangle`$.
2. It draws a random lift $\Gamma_j$ of $p^{-1}t_j$ modulo $qP$, and a random lift $r_j$ of $\Gamma_j$ modulo $T$. It sets $\rho_j=(\Gamma_j-r_j)/T$ and $\tau_j=\sum_m|\sigma_m(\theta\rho_j)|^{2k}$. It redraws $(\Gamma_j,r_j)$ until $\tau_j\le 2\beta^{2k}$.
3. It outputs $c_j=\theta(t_j-p\Gamma_j)/qP\bmod Q'$.

Then $\langle K_j,z\rangle-p\Gamma_j\equiv(qPc_j-Pb_j)/\theta$. So $w=(z,r,\rho)$ is a preimage of $y$, and of $y^{\circ}$ with $Z=z$. For a lift item, $z$ is a random lift of $\delta/\theta$ and $\pi=\theta z$. The direct item uses centered digits and remainders, and we take $`\Delta_{*}\ge 4`$ and $`\Delta_{*}^D\ge 2Q`$ so that these are in range.

**Lemma 5 (honest bounds).** Put $\Delta_z=\max_iQ_i$, $\Delta_r=T$, $\Delta_u=qP/T+2$ and $\Delta_d=p$. For a real tail parameter $x\ge 1$, put

```math
B_{\bullet}=\Delta_{\bullet}\sqrt{nx/4},\qquad\beta^{2k}=nm_k(\theta^2n\Delta_u^2/4)^k,
```

where $m_1=1$, $m_2=2+1/n$, and $`m_k=k!\,k^k/(k-1)^{k-1}`$ for $k\ge 3$. Then the following hold for all keys and inputs.

1. Each draw in step 2 passes with probability at least $1/2$.
2. Let $`w_1,\ldots,w_{M_0}`$ be honest preimages of one type, and draw the challenges after the run. Each entry of $\sum_i\alpha_iw_i$ has norm above $`\varphi_0B_{\bullet}`$ with probability at most $(n/2)xe^{1-x}$, where $\varphi_0=\sqrt{2M_0}$ for monomial challenges and $\sqrt{M_0}$ for ternary ones.

*Proof.* We show that each embedding has tails like a Gaussian in the plane. Call $Y\in\mathbb{C}=\mathbb{R}^2$ *$`V`$-light* if $`\mathbb{E}\,e^{\langle\gamma,Y\rangle}\le e^{V\Vert\gamma\Vert^2/2}`$ for all $\gamma\in\mathbb{R}^2$. For such a $Y$, a standard Gaussian $\gamma$ and $`0\le a<1`$,

```math
\mathbb{E}\,e^{a|Y|^2/2V}=\mathbb{E}\,e^{\sqrt{a/V}\langle\gamma,Y\rangle}\le\mathbb{E}\,e^{a\Vert\gamma\Vert^2/2}=1/(1-a).
```

Taking $a=1-1/x$ gives the tail bound $\Pr[|Y|^2>2Vx]\le xe^{1-x}$. Keeping two terms of the exponential series gives $`a^k\,\mathbb{E}(|Y|^2/2V)^k/k!\le a/(1-a)`$. For $k\ge 3$, taking $a=(k-1)/k$ gives the moment bound $\mathbb{E}|Y|^{2k}\le m_k(2V)^k$.

Given the history, one draw of an entry has independent mean-zero coefficients $x_i$, and $`\mathbb{E}\,e^{\gamma x_i}\le e^{\gamma^2\Delta^2/8}`$ by Hoeffding's lemma, with that entry's $\Delta$. For $z$ this is direct, for $r$ it holds given $\Gamma$, and each coefficient of $\rho$ lies in an interval of length $\Delta_u$. Since $\sum_i\cos^2(\pi i(2m+1)/n-\phi)=n/2$ for every $\phi$, each embedding of the entry, times any unit complex number, is $V_1$-light with $V_1=n\Delta^2/8$.

(1) By Markov's inequality it is enough to show $`\mathbb{E}\,\tau\le\beta^{2k}`$, and we may divide both sides by $\theta^{2k}$. For $k\ge 3$ use the moment bound. Otherwise let $v=\Delta_u^2/4$, which bounds each variance, and note that $`\mathbb{E}\,x_i^4\le\Delta_u^2v=4v^2`$. For $k=1$, Parseval gives the bound $n\cdot nv$.

For $k=2$, Parseval turns the trace into $n\Vert\rho\bar{\rho}\Vert_2^2$. The constant coefficient of $\rho\bar{\rho}$ is $\sum_ix_i^2$, with second moment at most $(n^2+3n)v^2$. The coefficient of $X^{n/2}$ is zero, because $\rho\bar{\rho}$ is its own conjugate and $X^{-n/2}=-X^{n/2}$. Every other coefficient is a signed sum of $n$ products $`x_ix_{i'}`$, over distinct unordered pairs $i\ne i'$. These are uncorrelated, so its second moment is at most $nv^2$. The total is $n(2n^2+n)v^2=nm_2(nv)^2$.

(2) Redrawing may bias a preimage, and the random signs of the challenges undo the bias. Write a monomial challenge as $`\epsilon_i\alpha'_i`$ with an independent uniform sign $\epsilon_i$. Fix the $`\alpha'_i`$, an embedding $\sigma$ and $\gamma$, and let $`X_i=\langle\gamma,\sigma(\alpha'_iw_{i,\bullet})\rangle`$ and $a=V_1\Vert\gamma\Vert^2/2$. Averaging $\exp(\sum_i\epsilon_iX_i)$ over the signs gives $\prod_i\cosh X_i$.

Given the history, the kept draw is one draw conditioned on an event of probability at least $1/2$. As $\cosh-1\ge 0$, the conditional mean of $\cosh X_i$ is at most $1+2(e^a-1)\le e^{2a}$. Peeling off the items, from the last evaluated to the first, shows that the fold is $2M_0V_1$-light. For ternary challenges each factor is $1+(\cosh X_i-1)/2$, with conditional mean at most $e^a$, so the fold is $M_0V_1$-light. In both cases $`2Vx=(\varphi_0B_{\bullet})^2`$. Apply the tail bound to each of the $n/2$ conjugate pairs of embeddings. ∎

### Joining rows into longer codewords

The server will commit to its rows as Reed–Solomon codewords, and each of the verifier's queries opens one position in every codeword. Fewer and longer codewords therefore give a shorter proof. The last lemma joins $G$ encoded rows into one codeword, using only small transforms.

**Lemma 6 (joining rows).** Let $t\equiv 1\pmod{2nG}$ be prime, let $`c_0,\ldots,c_{G-1}\in\mathbb{F}_t[X]`$ have degree below $n$, and put $F(Y)=\sum_iY^ic_i(Y^G)$. The values of $F$ on the multiplicative group of order $2nG$ form one Reed–Solomon codeword of rate $1/2$, whose message is the interleaved coefficients. They are computed from the values of the $c_i$ on the group of order $2n$ by $2n$ twisted transforms of size $G$.

*Proof.* The coefficient of $Y^{i+Gl}$ is coefficient $l$ of $c_i$, so $`\deg F<nG`$. The map $y\mapsto y^G$ is onto the group of order $2n$, with fibers $`\{y_0\vartheta^l\}`$ for $\vartheta$ of order $G$. On a fiber, $F(y_0\vartheta^l)=\sum_i\big(y_0^ic_i(y_0^G)\big)\vartheta^{il}$, which is a Fourier transform after a twist by the powers of $y_0$. ∎

### What Lean checks

[The Lean proofs](../../lean/zero-knowledge/encrypted-run-proofs/) cover Lemma 1 apart from its bound for the direct item, both parts of Lemma 2, and Lemma 4. They also join the three for one keyed operation with monomial folds. Let $S=2h\varphi$, $0\le\beta\le SB_u$ and $Q_0>2n(SB_u)^{2k}$. If its top bits pass the trace test and its output has no lift within the bound of Lemma 1, then all $\kappa$ folds have $N\le\varphi$ with probability at most $(2h)^{-\kappa}$ (`keyed_switch_ring`). Theorems 1 and 2 are proved on paper.

## C. The evaluation proof

The server commits to the output of every operation and to the extra data, which fixes all the items. The verifier chooses the folds. The server then commits to the folded preimages, which are few enough for a generic argument to show that they are short. Sumchecks tie the two commitments together, by showing that each folded preimage maps to the same fold of the items, and that the traces are right. All of these are equations between rows, so they are checked one prime at a time.

### Tables and tools

For each prime $t$ of $p$, $`Q_{\top}`$, $P$ and $Q_0$, challenges come from an extension field $`\mathbb{E}_t=\mathbb{F}_{t^{e_t}}`$. A *table* $\mathsf{T}[I,m]$ is a list of rows indexed by $I$, padded with zeros to a power of two. Its multilinear extension is $\tilde{\mathsf{T}}(\xi)=\sum_J\mathrm{eq}(\xi,J)\mathsf{T}[J]$, where $\mathrm{eq}$ is the multilinear Lagrange weight, and it has at most $n_v$ variables. A *claim* is an equation $\tilde{\mathsf{T}}(\xi)=a$.

We measure soundness round by round, as Fiat–Shamir requires. A public-coin oracle protocol has *round-by-round error* $\epsilon$ for a language if every statement outside the language has a set of *doomed* partial transcripts with three properties. The empty transcript is doomed. A full transcript that is doomed is rejected. And after a doomed transcript and any message from the prover, a uniform challenge leaves the set with probability at most $\epsilon$.

We use three tools, and take their properties as hypotheses. The first two are perfectly complete.

The *table commitment* $\mathsf{SC}$ encodes a table over $`\mathbb{F}_t`$ as a string that the verifier can query. It binds only up to a list: each string $O$ has a set $\mathrm{List}(O)$ of at most $\Lambda$ tables. The honest encoding of $\mathsf{T}$, which we call an *exact string*, has the list $`\{\mathsf{T}\}`$. The protocol that opens a set of claims has error $`\epsilon_{SC}`$ when no single member of the list meets them all. We have in mind Reed–Solomon codewords with a multilinear opening, as in WHIR by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586). The list is then the codewords within some radius of $O$, below the code's distance.

The *generic argument* $\mathsf{GA}$ has a commit phase that fixes one integer vector, and then proves circuit statements about that vector. Both phases have error $`\epsilon_{GA}`$. Sending the vector in the clear is an instance, with $`\epsilon_{GA}=0`$, and Section G sketches a succinct one.

The *shortness test* $\mathsf{Sh}$ is a circuit that accepts every $w$ of size at most $\varphi_0$, and only $w$ of size at most $\varphi_1$, for reals $\varphi_0\le\varphi_1$. One instance tests over the integers that $n$ times the constant coefficient of $`(w_{\bullet}\bar{w}_{\bullet})^2`$ is at most $`n(\varphi_0B_{\bullet})^4`$, for each entry. By the proof of Lemma 4, it has $\varphi_1=(n/2)^{1/4}\varphi_0$.

The items themselves are never committed. Their tables are *derived* from other tables, their *parents*, by four rules:

- a sum;
- a *route*, $`\mathsf{T}[I,m]=\sum_{I'}A[I,I']\mathsf{T}'[I',m]`$, where the public sparse matrix $A$ holds the run's wiring;
- a *transform*, $`\mathsf{T}[I,m]=\sum_{m'}\Phi_{\iota(I)}[m,m']\mathsf{T}'[I,m']`$, where each public matrix $`\Phi_{\iota}`$ acts within a row, as an automorphism, the map from coefficients to rows, or the sum over $m$;
- an entrywise product of at most $2k$ tables.

**Lemma 7 (reduction).** A claim on a derived table reduces to claims on its parents, so that a false claim leads to rejection or to some false claim on a parent, with error $`(2k+1)/|\mathbb{E}_t|`$ per round. True claims lead to true claims.

*Proof.* For a sum, the prover sends the summands' values and the verifier adds them. In the other cases the claim reads $`a=\sum_J\Omega[J]\prod_i\mathsf{T}_i[J]`$, with a public table of weights $\Omega$ and at most $2k$ parents. For a product, $\Omega=\mathrm{eq}(\xi,\cdot)$. For a route the sum runs over $I'$, with $\Omega[I']=\tilde{A}(\xi_I,I')$ and the parent's extension taken at $\xi_m$ in the second index. For a transform, $`\Omega[I,m']=\mathrm{eq}(\xi_I,I)\tilde{\Phi}_{\iota(I)}(\xi_m,m')`$.

Run the sumcheck on the product of the extensions. In a round with a false running claim, the polynomial sent either fails the sum test or differs from the true one. Both have degree at most $2k+1$, so they agree at the challenge with probability at most $`(2k+1)/|\mathbb{E}_t|`$. At the end the prover sends the parents' values, and the verifier computes $\tilde{\Omega}$ and tests the product. If the last claim is false and the test passes, then one of those values is false. ∎

### The protocol

A *batch* is a list of at most $M_0$ items of one type, padded with zero items, and each batch is folded $\kappa$ times. Keyed items share a type only if they have the same key and the same level $(Q,q)$. Key-free items need only the same level. The choice of challenges fixes $\theta$, the slack, and the error $\epsilon_f$ of one fold:

| Challenges | $\theta$ | $S$ | $\epsilon_f$ |
| --- | --- | --- | --- |
| Monomial | 2 | $2h\varphi_1$ | $1/2h$ |
| Ternary | 1 | $2\varphi_1$ | $1/2$ |

We require $M_0\ge 2$, $0\le\beta\le SB_u$ and $Q_0>2n(SB_u)^{2k}$. The last of these keeps the traces from wrapping around.

The statement holds the keys, the input ciphertexts and the fixed constants as exact strings, for every prime, including those of $P$. The verifier reads the slots $\delta$ and the output $`c^{*}`$ in the clear.

1. *Commit to the run.* For each prime the prover sends one string $O_t$. It holds the rows of all outputs $c$, all top bits $\rho$, all lifted constants $\pi$ and the free residues of $Z$. The verifier sends uniform points $\xi_t^0$.
2. *Pin it.* The prover sends the values of these tables' extensions at $\xi_t^0$. They are *pins*: each singles out one table from its string's list, before the folds are known. The verifier sends one $\kappa\times M_0$ matrix of challenges $`(\alpha_{li})`$, which serves for all batches.
3. *Commit to the folds.* Under $\mathsf{GA}$, the prover commits to the folded preimage $`w_{\mathcal{B},l}=\sum_i\alpha_{li}w_{\mathcal{B},i}`$ for each batch $\mathcal{B}$ and fold $l$, to all traces $\tau$, and to the direct item's preimage $`w_{*}`$. The verifier sends uniform points $\xi_t^1$.
4. *Tie them together.* For each $t$, the *residue table* $`\mathsf{Res}_t`$ lists what should vanish modulo $t$. It has the rows of $`\sum_i\alpha_{li}y_{\mathcal{B},i}-\Psi(w_{\mathcal{B},l})`$ and of $`y_{*}-\Psi(w_{*})`$, in every component whose modulus $t$ divides. For $t\mid Q_0$ it also has the values $\sum_m(\theta^2\hat{\rho}[m]\hat{\rho}[n-1-m])^k-\tau$. The parties reduce the claim $`\widetilde{\mathsf{Res}}_t(\xi_t^1)=0`$, as described below, to claims on strings, on clear tables and on the vector that $\mathsf{GA}$ holds.
5. *Open.* The verifier checks the claims on clear tables. Each string is opened once, for its claims and its pin. $\mathsf{GA}$ proves that every $`w_{\mathcal{B},l}`$ passes $\mathsf{Sh}$, that $`w_{*}`$ is in range, that $0\le\tau\le 2\beta^{2k}$ for every trace, and that the claims on rows of its vector hold.

In step 4 the claim is first split into its parts. The part with the folded items is the sum, over batch, component, $i$ and $m$, of $`\mathrm{eq}\cdot\Omega_{\alpha}[i,m]\cdot\hat{y}`$, where

```math
\Omega_{\alpha}[i,m]=\sum_l\mathrm{eq}(\xi_l,l)\,\hat{\alpha}_{li}[m].
```

So all $\kappa$ folds take one sumcheck of degree 3, which is analyzed as in Lemma 7. The tables of $\hat{y}$, of $\hat{\Psi}(w)$ and of the traces are derived in a constant number of steps from the strings, the clear tables and the vector, and Lemma 7 carries their claims down to these.

The weights $`\Omega_{\alpha}`$ are cheap even for monomials. With $\varpi=\omega_t^{n/h}$, of order $2h$, the row of $X^{cn/h}$ is $\varpi^{(2m+1)c}$. This depends only on $m\bmod h$, and its extension is $`\varpi^c\prod_{b<\log_2h}(1-\xi_b+\xi_b\varpi^{2^{b+1}c})`$. So the prover fills $`\Omega_{\alpha}`$ with $\kappa hM_0$ products per prime, and the verifier evaluates it with $O(\kappa M_0\log h)$.

### Soundness and completeness

The noise of the output is bounded by following the run. Start from bounds $B_s$, $B_E$, $`B_E^{*}`$ and $A_0$ on the secrets and the keys' noises, as in Lemma 1, and a bound $`B_{\mathrm{in}}`$ with which the inputs carry their plaintexts. Give each lifted constant the norm $SB_d$. A linear form then has the bound $|\pi_0|+\sum_i|\pi_i|B^{(i)}$, where $B^{(i)}$ is the bound of $c^{(i)}$. A product's triple has the bound $`\sum_iB_{U^i}B_{V^i}`$, any other triple has $B_U$, and an output has the bound of Lemma 1. Let $`B_{\mathrm{out}}`$ be the resulting bound on the coefficients for $`c^{*}`$.

**Theorem 1 (evaluation proof).** Assume the three tools above.

1. For the language of good statements, the protocol has round-by-round error

   ```math
   \epsilon=\max\Big(\epsilon_f^{\kappa},\ \binom{\Lambda}{2}\sum_t\frac{n_v}{|\mathbb{E}_t|},\ \max_t\frac{\max(n_v,2k+1)}{|\mathbb{E}_t|},\ \epsilon_{SC},\ \epsilon_{GA}\Big).
   ```

2. Let the statement be good. Take any secrets $s,s_0$, noises and input lifts that satisfy the key equations and the bounds. Then some $`f^{*}\equiv c_0^{*}-c_1^{*}s_0\pmod{q_0}`$ has $`\Vert f^{*}\Vert_{\infty}\le B_{\mathrm{out}}`$ and equals the value of the run modulo $p$. No condition on the intermediate bounds is needed.

3. With the parameters of Lemma 5 and $n_b$ batches, the honest prover of Section B is accepted, for all keys and inputs, except with probability $\epsilon_c=n_b\kappa(D+4)(n/2)xe^{1-x}$. It sees when it has failed, and it makes at most two draws per remainder on average.

*Proof of (1).* Fix a statement that is not good. After step 1, the transcript is doomed if, for every $t$, the members of $\mathrm{List}(O_t)$ take distinct values at $\xi_t^0$. Two distinct multilinear polynomials agree at a uniform point with probability at most $`n_v/|\mathbb{E}_t|`$, which gives the second term.

If some pin matches no member, then that opening has no witness, whatever claims join it. The transcript stays doomed, and then follows the doomed set of $\mathsf{SC}$. Otherwise the pins fix all rows, and hence all items, before the matrix is drawn. Some item is not fine, so one of three cases holds.

- (a) A batched item has $N(\theta y)>S$.
- (b) The item of an operation has a preimage of $\theta y$ of size at most $S$, with some $|u_j|>\beta$.
- (c) The direct item has no preimage in range.

After the matrix, the transcript is doomed in cases (b) and (c). In case (a) it is doomed if some true fold $`Y_l=\sum_i\alpha_{li}y_i`$ of that batch has $N(Y_l)>\varphi_1$. The $\kappa$ folds are independent, so Lemma 2 gives the first term.

Step 3 fixes the vector. If it violates $\mathsf{Sh}$ or a range, then the statement of $\mathsf{GA}$ in step 5 is false, and the transcript stays doomed and then follows $\mathsf{GA}$. Otherwise some $`\mathsf{Res}_t`$ is nonzero. In case (a), $\Psi(w_l)\ne Y_l$ because $\mathrm{sz}(w_l)\le\varphi_1$, and since the moduli are squarefree, some component differs modulo one of its primes. In case (b), $u_j\equiv\theta\rho_j\pmod{Q_0}$, so zero residues at all primes of $Q_0$ would give $|u_j|\le\beta$, by Lemma 4 with $B=SB_u$. Case (c) is immediate.

Fix such a $t$. The claim of step 4 is false except with probability $`n_v/|\mathbb{E}_t|`$. From here the transcript is doomed while a test has failed or a pending claim is false, and Lemma 7 bounds each round, which gives the third term. At the end, a false claim on a clear table is rejected. A false claim on a string leaves its opening without a witness, since only one member meets the pin, or the list is a single table. A false claim on the vector makes the statement of $\mathsf{GA}$ false. The transcript follows the doomed set of one such opening or statement to the end.

*Proof of (2).* Fix the outputs and preimages that goodness provides, using Lemma A.2 for key-free items. A lift item gives a $z$ with $`z\equiv\pi\pmod{Q_{\top}}`$, $z\equiv\delta\pmod{p}$ and $|z|\le SB_d$, which serves as the constant in $\mathcal{R}$. By induction, every stored ciphertext carries its value with its bound. A linear form has the lift $\pi_0+\sum_i\pi_if^{(i)}$. A product's triple has the phase $\sum_i(U_0^i-U_1^is)(V_0^i-V_1^is)$ and the lift $`\sum_if_{U^i}f_{V^i}`$. The other triples have the lifts $\psi(f_U)$ and $f_U$. Lemma 1 then gives the output's lift.

*Proof of (3).* All residues are zero, by linearity and, for the traces, by the identity in Lemma 4. A preimage has at most $D+4$ entries, so Lemma 5 and a union bound give $`\mathrm{sz}(w_{\mathcal{B},l})\le\varphi_0`$ for all folds, except with probability $\epsilon_c$. ∎

Folding cannot shrink a batch of at most $\kappa$ items. Such a *small batch* may use the identity matrix in place of $`(\alpha_{li})`$, so that $\mathsf{GA}$ holds the preimages themselves, and Theorem 1 still holds. In case (a), $N(\theta y)>S\ge\theta\varphi_1$ gives $N(y)>\varphi_1$ with no error. For part (3), Lemma 5(2) with one item and a monomial challenge bounds the size by $\sqrt{2}\le\varphi_0$. Outside small batches, the digits and low remainders of keyed items are committed only as folds.

### The non-interactive proof

We compile the protocol as [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) do. Strings become Merkle trees over a random oracle $H$ with 256-bit output, and the root of an exact string is an *exact root*. Each challenge is hashed from a running state. Before the first message, this state absorbs the whole statement, as the run's name, the exact roots, $\delta$ and $`c^{*}`$, along with a fresh 256-bit salt. If the exact roots are computed honestly, then with $q_H$ queries in all and $n_r$ rounds, a statement that is not good is accepted with probability at most

```math
\varepsilon_{ev}=(q_H+n_r)\epsilon+3(q_H^2+1)2^{-256}.
```

We need this one bound to cover all of a client's sessions, in which the server picks its statements adaptively. To prove that, we fix the format of the hash inputs.

The *run name* comes from a list that does not depend on $H$. It fixes all parameters, the run with its constants and wiring, every length, height and alphabet, and a default symbol for each string. It also fixes a schedule of *stages*, in which the state absorbs data. The exact roots come first, one per stage, and then the messages in order, with message $i$ ending at stage $`\mathsf{st}_i`$ and $`\mathsf{st}_1<\cdots<\mathsf{st}_{n_r}`$. An empty message takes one stage. Every message is followed by a challenge, which after a last answer is drawn from a one-point set. Round-by-round error, including that of the tools, is read with this convention.

The inputs of $H$ are injectively encoded, with their kind. The protocol uses four kinds. They point to one another by digests, which we call *links*, each for a given height or stage. Any other input has no link.

- A *leaf* input has height 0. It holds one symbol of a string, which may be a block of words that are read together.
- A *node* input has a height $\mathsf{ht}\ge 1$, and holds two links for height $\mathsf{ht}-1$.
- A *state* input has a stage number $\mathsf{st}$. At stage 0 it holds the run name, $\delta$, $`c^{*}`$ and the salt, and has no link. At a later stage it holds the previous state's digest, which is a link for stage $\mathsf{st}-1$. It also holds either clear data or one root, which is a link for the height stated with it.
- A *sampler* input holds a stage number, a counter and one link for that stage. Its hash is a *sampler value*.

Challenge $i$ is the output of a fixed sampler on a fixed number of sampler values for the digest of stage $`\mathsf{st}_i`$. The sampler may fail. On uniform values, and given that it does not fail, its output is distributed as the challenge of the oracle protocol. The samplers' total probability of failure adds to $\epsilon_c$.

The verifier calls $H$ on all state and sampler inputs of the proof, and on the path of every symbol that it reads. It rejects ill-typed data, a failed sampler, and a path that does not end in its root. Otherwise it decides as the oracle verifier does. The tools $\mathsf{SC}$ and $\mathsf{GA}$, as oracle protocols, do not call $H$. In this format the bound holds however many proofs are verified.

**Lemma 8 (adaptive compilation).** Take any experiment with unbounded time and classical queries to $H$, whose other randomness is independent of $H$. Let all parties together, setup and verifiers included, call $H$ on at most $q_H$ inputs. They choose statements and proofs adaptively, and run any number of verifications. A verification *counts* if each of its exact roots is the root of the tree of the statement's exact string, and every call of that tree is made at some time in the experiment. Let $\epsilon$ bound the round-by-round error for every run on the list. Then the probability that some verification that counts accepts a statement that is not good is at most

```math
q_H\epsilon+(3q_H^2+q_H)2^{-257}\le\varepsilon_{ev}.
```

If the number $\mathsf{N}$ of inputs has no fixed bound, as with repeated attempts, this holds with $`q_H^2=\mathbb{E}\,\mathsf{N}^2`$.

*Proof.* Barring an accident among the digests, a state already determines its statement and its partial transcript when it is first hashed. So each query is one try at leaving a doomed set, whichever proofs later use it. The argument follows Lemma 1 of [the page on inversion gates](../short-proofs/inversion-gates.md).

Fix one doomed set for each run name and each statement that is not good, and sample $H$ lazily. An *entry* is a called input with its value, and entries are ordered by first call. A *clash* occurs when a new entry, other than a sampler entry, has a value that equals the value of an older entry, or a link of an older entry or of itself. That value is uniform given the past, and the $i$-th entry has at most $(i-1)+2i$ targets. So a clash has probability at most $`\sum_{i\le q_H}(3i-1)2^{-256}=(3q_H^2+q_H)2^{-257}`$.

A link for a height *resolves* to a leaf or node entry of that height whose value it is, and a link for a stage resolves likewise to a state entry of that stage. Until there is a clash, a link resolves to at most one entry, which is older than the holder of the link, and no later entry changes this. So the *reading* of an entry, the tree that we get by resolving links repeatedly, is fixed once the entry exists. A root reads as the string of the symbols in its leaves, with the default symbol wherever a path does not resolve or a leaf is ill-typed.

Call a state entry of stage $`\mathsf{st}_i`$ a *challenge entry* of round $i$ if

- no clash has occurred up to and including it;
- its chain resolves down to stage 0, follows the schedule of the run named there, and has well-typed clear data;
- its exact roots read as the exact strings of some statement for that run, with the $\delta$ and $`c^{*}`$ of stage 0.

That statement is unique, since the list of an exact string has one member. The reading also gives messages 1 to $i$, and the chain's entries at stages $`\mathsf{st}_1,\ldots,\mathsf{st}_{i-1}`$ are challenge entries whose readings are subtrees.

When a challenge entry arises, we draw its sampler values at once and keep them for later calls, which does not change the experiment's distribution. The entry's value is neither a link nor the value of an older entry. So none of these sampler values was drawn before, and they are uniform given everything drawn so far.

Call a challenge entry of round $i$ *lucky* if its statement is not good, no sampler on its chain fails, the transcript of the first $i-1$ messages and challenges is doomed, and its extension by message $i$ and the entry's challenge is not. The statement, the earlier transcript and message $i$ are fixed before the sampler values are drawn, and neither goodness nor the doomed sets depend on $H$. So each new entry is lucky with probability at most $\epsilon$ given the past, and some entry is lucky with probability at most $q_H\epsilon$.

Now suppose that there is never a clash, and that a verification that counts accepts a statement that is not good. Every digest that the verifier recomputes is the value of a call made in the experiment. So is every link in the trees of its exact strings, roots included, and each of these resolves to its call. Hence the verifier's state entries at stages $`\mathsf{st}_1,\ldots,\mathsf{st}_{n_r}`$ are challenge entries for this statement. They give the successive prefixes of one full transcript, which has the verifier's clear data and challenges and agrees with every symbol that it reads. The oracle verifier accepts this transcript, so it is not doomed, while the empty one is. The entry of the first round that leaves the doomed set is lucky.

For unbounded $\mathsf{N}$, the event $\mathsf{N}\ge i$ is fixed before the $i$-th value is drawn. So the two sums give $`\epsilon\,\mathbb{E}\,\mathsf{N}+2^{-257}\,\mathbb{E}(3\mathsf{N}^2+\mathsf{N})`$, and $`\mathbb{E}\,\mathsf{N}\le q_H`$. ∎

### Two variants

Lemma 8 covers the proof of a single run with exact strings. For the next two variants we only sketch the non-interactive bounds.

*Pinned keys.* To know that a root is exact, one has to encode and hash the whole table, and the keys are large. An exact string may instead be replaced by any string, with a pin at a point hashed from its root. The pin goes in the statement, which then refers to the one member of the list that matches it. By the first paragraph of the proof of Theorem 1(1), this should add $q_H$ times the second term of $\epsilon$ to the bound.

*Joint proofs.* One client may have too few operations to fill a batch, but several clients' runs can share key-free batches. Lift items are still batched per run, and all exact strings are pinned in step 2. The verifier of one run treats the other runs' strings as messages from the prover, and skips their claims modulo $p$. Parts (1) and (2) of Theorem 1 hold for the goodness of its own items, because Lemma 2 needs only that all items are fixed before the matrix. The second term of $\epsilon$ is then summed over all pinned strings, and the states before the first message absorb a digest of every run's statement.

Each client has to wait for the whole batch. It also opens every other client's strings, and so learns whose keys share its batch, unless it checks a further proof wrapped around the joint one.

### What the proof costs

Evaluation spends about $\log_2n$ products on each word, in its transforms. The proof adds $\kappa$ additions per word for the folds, and a few products in $`\mathbb{E}_t`$ for the sumchecks. If we accept an error that is negligible but well above $2^{-\lambda}$, both fit within $O(\log n)$. Proving a wide run then costs a constant multiple of evaluating it.

We count products modulo a prime. Let $W$ be the number of words in the outputs, inputs and constants, and let $\ell_0$ be the number of primes of $Q_0$. Put $e=\max_te_t$, and let $\mathsf{M}(e)\le e^2$ be the cost of a product in $`\mathbb{E}_t`$. We charge the redraws to evaluation at the enlarged moduli. We do the same with the conversion of digits and remainders to mixed radix, which is of the same order as the base conversions that an operation already makes.

**Proposition 9 (cost of keyed proofs).** Assume the following.

- Linear forms and triples have $O(1)$ terms per operation, in an average that weights each operation by the number of primes of its level. Also $D=O(1)$, and $qP$ and $Q$ have $O(1)$ times as many primes as $Q'$.
- Batches are at least half full, except for $O(1)$ of them and for $O(\log n)$ small batches of $O(1)$ items. Also $\kappa h\le n$ and $\kappa\le M_0$.
- $\mathsf{SC}$ costs $`c_{SC}`$ per word. $\mathsf{GA}$ costs as much as $\gamma\ge 1$ operations for each preimage that it holds, and $O(n)$ for each trace.

Then, beyond evaluation, the prover spends

```math
O\big((\kappa+\mathsf{M}(e)+c_{SC})W+\ell_0Mn(\log n+c_{SC}+k^2\mathsf{M}(e))\big),
```

plus $\gamma\kappa$ operations per folded batch, $\gamma$ per item of a small batch and for the direct item, $`O(n(\mathsf{M}(e)\log n+c_{SC}))`$ per key and prime, $O(\kappa hM_0)$ per prime, and $O(\kappa(\mathsf{M}(e)+\log n))$ times the words of one item for each folded batch that is less than half full.

Suppose further that

- $n\ge\lambda$, and $n$, $W$, $M_0$, $\Lambda$, $S$ and $B_u$ are polynomial in $\lambda$;
- primes have $\Theta(\log n)$ bits, $k=O(1)$ and $`c_{SC}=O(\log n)`$;
- the challenges are monomial with $h\approx\sqrt{n}$, and $\kappa$ and every $e_t$ equal $\lceil\sqrt{\log_2n}\rceil$;
- evaluation alone, with its transforms, takes time $`T_{HE}=\Omega(W\log n)`$;
- when the moduli are enlarged, $n$ grows at most in proportion to $`\log_2PQ_{\top}`$;
- the top level has a half-full batch, and $M_0$ is at least each of $\gamma\log_2n$, $\gamma\kappa$, $(\log_2n)^2$, and $\log_2n$ times the number of primes.

Then the server's time is $`O(T_{HE})`$, at error $`2^{-\Omega(\log^{1.5}\lambda)}+\epsilon_{SC}+\epsilon_{GA}`$.

*Proof.* A preimage has $O(1)$ words per output word, and folding adds each of them $\kappa$ times, rotated or signed. A term takes $O(1)$ rows for each prime of its level, so by the first hypothesis the terms take $O(W)$ words. The tables have $O(W+\ell_0Mn)$ entries in all, counting those of the folded preimages of half-full batches, since $\kappa\le M_0$. The folds of the other batches and the table $`\Omega_{\alpha}`$ give the last two terms. A sumcheck on a product of $d$ tables of $L$ entries costs $O(d^2L)$ products in $`\mathbb{E}_t`$, because the tables halve in each round. The weights cost one product per entry or per nonzero of $A$, and one transform or permutation per $`\Phi_{\iota}`$. Each $\rho$ needs $\ell_0$ transforms.

In the second part $S$ and $B_u$ are polynomial, so $\ell_0=O(1)$. Each level and $P$ gain $O(\log n)$ bits, which is a constant factor. The additive terms are $O(M_0)$ operations per batch or key, which the half-full batches absorb. This includes the last two, since $\kappa h\le n$ and $\kappa\mathsf{M}(e)=O(\log^{1.5}n)$. The small batches and their keys add $O(\gamma\log n+\log^2n)=O(M_0)$ operations at the top level, which the half-full batch there absorbs. ∎

Our shortness test and the choice $T=\lceil qP/8S\rceil$ do keep $S$ and $B_u$ polynomial. Of $`c_{SC}=O(\log n)`$, Lemma 6 gives the encoding, and the costs of hashing and opening are hypotheses.

At error $2^{-\lambda}$, both $\kappa$ and $e$ are $\Theta(\lambda/\log\lambda)$, and our bound on the overhead becomes $O((\kappa+\mathsf{M}(e))/\log n)$. We do not know whether a constant is possible there, whether the overhead can be $1+o(1)$, or how to treat bootstrapping. For general Boolean circuits, [Ron-Zewi and Rothblum](https://eprint.iacr.org/2021/1673) reach constant overhead at constant error. Width is essential to our bound: a narrow run has only small batches, and pays the generic argument's $\gamma$ for every operation.

The verifier runs the two tools and, for each prime, $O(n_v)$ rounds of sumcheck, $O(\kappa M_0\log h)$ products for the folds and $O(n\log n)$ per key. It also evaluates the wiring sums $\tilde{A}$ and $`\sum_{\iota(I)=\iota}\mathrm{eq}(\xi,I)\mathrm{eq}(\xi',I)`$. We call the wiring *succinct* if these take time $\mathrm{polylog}(M)$, which needs it to be uniform or preprocessed. A clear table of $\ell$ words modulo $p$ costs $`e_p\ell+O(\sqrt{\ell}\,\mathsf{M}(e_p))`$ products, if $\mathrm{eq}$ is split into two halves.

## D. What we ask of delegated proving

We now return to the client. Its relation $R(x,w)$ is defined on $`\mathbb{F}_p^{\ell_x}\times\mathbb{F}_p^{\ell-\ell_x}`$ and is false on ill-typed inputs. The verdict is $\mathsf{b}=R(x,w)$.

The client is a deterministic function of a 256-bit seed and a request. So cloning it, rolling it back or restoring it from a backup all amount to repeating requests, which the games allow. From its seed it derives one *client key* for each run name and account, and each request names one of these. We require of its code that each step takes a time fixed by public lengths and by the step's visible outcome. Faults and stolen seeds are outside the games. A long-term key inside $w$ must be independent of the seed, or it costs one more PRF term.

The public parameters $`\mathsf{pp}=(\mathsf{pp}_R,\mathsf{pp}_{\Pi})`$ are those of the relation and those of the protocol. The relation and the making of $x$ use only $`\mathsf{pp}_R`$, which is honestly generated and given to the simulator and the extractor. They use no oracle that the simulator or the extractor observes or programs.

**Knowledge soundness.** Take any efficient prover that plays client and server together, and outputs a statement $x$ and a proof $\pi$. An extractor that reads its oracle queries outputs $w'$, with $\Pr[\pi\text{ is accepted for }x\text{ and }R(x,w')=0]\le\delta_k$.

**Hiding.** An environment $\mathcal{Z}$ plays both the user and the server. It sends requests for any step to any client key, in any order and number, and sees all replies and aborts. It chooses each *user input* $(\eta,x,w)$, true or false, including the nonce $\eta$. In the ideal world a straight-line simulator makes $`\mathsf{pp}_{\Pi}`$ and all the replies. For each request it sees only the key's name, the server's message and this *leak*:

- the name of the earliest first-step request to this key with the same user input, if there is one;
- at the last step, if there is such a request, $(x,1)$ when the verdict is true, and the bit 0 otherwise.

The error $\varepsilon$ is the advantage of $\mathcal{Z}$ in telling the two worlds apart.

**Non-malleability.** The client's proofs should not help the server to prove other statements. Split $\mathcal{Z}$ into a user and a server $\mathcal{A}$, and let only $\mathcal{A}$ query the protocol's oracles. In the ideal world, $\mathcal{A}$ outputs $(x',\pi')$, where $(x',1)$ was never leaked. An extractor that reads the queries of $\mathcal{A}$ outputs $w'$. The error $`\delta_{nm}`$ bounds the probability that $\pi'$ is accepted and $R(x',w')=0$.

## E. Verify, then decrypt

Theorem 1 speaks only of keys and inputs within bounds, and a cheating client could choose others. So the client must prove that its keys and ciphertexts are well formed. That proof, the *certificate*, is expensive, and we arrange to need it only once, in a *registration*.

To that end the client encrypts just one plaintext under BGV: the key $\chi$ of a pseudorandom *pad*. In each session it adds a fresh pad to its statement and witness, and the run removes the pad under encryption. Every vector is the padding of some input, so a session has no ciphertext to certify.

### Tools

The pad is an efficient map $`\mathsf{pad}:\mathcal{R}_p\times\mathbb{F}_p^{\ell_{\nu}}\to\mathbb{F}_p^{\ell}`$, with $`p^{\ell_{\nu}}\ge 2^{256}`$. For $\chi$ drawn from its key distribution, it is pseudorandom on distinct uniform nonces, with advantage $`\mathrm{Adv}_{\mathrm{pad}}`$. We also use a function $\mathsf{PRF}$ with 256-bit keys, injectively encoded inputs, outputs in any set that we need, and advantage $`\mathrm{Adv}_{\mathrm{prf}}`$. A commitment $\mathsf{Com}$, given as a circuit, has advantages $`\mathrm{Adv}_{\mathrm{hide}}`$ and $`\mathrm{Adv}_{\mathrm{bind}}`$. For BGV, $`\mathrm{Adv}_{\mathrm{cpa}}`$ is the IND-CPA advantage given all the keys $K$. They form a cycle, and include the key from $s$ to $s_0$.

The simulator has to make the client's proofs without its secrets, so we give it a *simulation trapdoor*, following [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). Let $G_0$ be a pseudorandom generator from 256 to 512 bits, with advantage $`\mathrm{Adv}_{G_0}`$, and let $`\mathsf{pp}_{\Pi}`$ hold a uniform 512-bit string $y_0$. A *trapdoor proof* of $\Phi$ under a label is a non-interactive argument of knowledge for "$`\Phi`$ holds, or $G_0(t)=y_0$". Nobody generates a secret, since $y_0$ is a public constant. Whoever found a preimage $t$ could forge proofs, but a uniform $y_0$ almost certainly has none.

We assume that trapdoor proofs are perfectly complete, and witness-indistinguishable over many proofs with advantage $`\mathrm{Adv}_{\mathrm{wi}}`$. They use an oracle $O$ that is independent of $H$, and every call starts with a *prefix*, which is the label and the statement. A straight-line extractor reads only the queries with that prefix, and fails with probability $`\delta_{\mathrm{ext}}`$. The costs of Section G assume that a 256-bit digest replaces the prefix, in which case $`\delta_{\mathrm{ext}}`$ includes $q_O^22^{-257}$ for $q_O$ queries.

### The run and the certificate

The run name $\mathsf{pid}$ comes from a list in the code of the client and the verifier. It fixes $\mathsf{pp}$, all other parameters, the client's algorithms byte for byte, the run and the norms of its fixed constants. A public setup computes the exact roots of those constants and the wiring.

The run reads one ciphertext $`c_{\chi}`$, lifted constants whose slots are $\delta=(\nu,d)$, and nothing else. Here $\nu$ is a nonce and $d$ is the padded input. Put $(x',w')=d-\mathsf{pad}(\chi,\nu)$. For *all* $(\chi,\nu,d)$, the run's value must be $(\mathsf{b}',x')$ on a fixed set $J$ of $1+\ell_x$ coefficients, where $\mathsf{b}'=1$ if and only if $R(x',w')=1$.

The certificate's relation $`\mathrm{WF}(K,c_{\chi},\mathsf{cm})`$ has the witness $`(s,s_0,E,f_{\chi},\mathsf{salt})`$. It checks all key equations, that $`f_{\chi}`$ is a lift of the phase of $`c_{\chi}`$, and that $\mathsf{cm}=\mathsf{Com}(s_0;\mathsf{salt})$. It also has norm tests, which imply the *certified bounds* on $|s|$, every noise, $`|f_{\chi}|`$ and $\Vert s_0\Vert_1$. Such tests may be loose, so we keep separate *honest bounds*. Honest keys pass $\mathrm{WF}$ and meet the honest bounds except with probability $`\delta_{wf}`$.

Let $B^{\mathrm{cert}}$ and $B^{\mathrm{hon}}$ be the values of $`B_{\mathrm{out}}`$ under the two sets of bounds. The client will prove that its decrypted phase lies within a range $B_m$, where

```math
B^{\mathrm{hon}}\le B_m<q_0/2,\qquad B^{\mathrm{cert}}+B_m<q_0.
```

The first condition lets an honest client pass. The second ensures that even the noisiest certified keys cannot wrap a phase around $q_0$ and back into range.

### Registration and sessions

To register, the client computes its client key $\mathsf{ak}=\mathsf{PRF}(\mathrm{seed};\mathsf{pid},\mathrm{account})$. It derives $s$, $s_0$, $K$, $\chi$, $`c_{\chi}`$, $\mathsf{salt}$ and its randomness from separate inputs of $\mathsf{PRF}(\mathsf{ak};\mathrm{reg},\cdot)$, and aborts if they fail $\mathrm{WF}$. It sends $`\mathsf{rk}=(K,c_{\chi},\mathsf{cm},\pi_{wf})`$, where the certificate $`\pi_{wf}`$ is a trapdoor proof of $\mathrm{WF}$ under the label $(\mathrm{reg},\mathsf{pid})$.

The client also computes a digest $\mathsf{dg}$, made of $\mathsf{cm}$ and the exact roots of $`(K,c_{\chi})`$. It needs this digest in every session but keeps no state. So it sends a 256-bit $\mathsf{tag}=\mathsf{PRF}(\mathsf{ak};\mathrm{mac},\mathsf{dg})$, by which it will recognize the digest when the server hands it back.

A session goes as follows.

1. On the user input $(\eta,x,w)$, the client sends $\nu=\mathsf{PRF}(\mathsf{ak};\mathrm{non},\eta,x,w)$ and $d=(x,w)+\mathsf{pad}(\chi,\nu)$. It does not evaluate $R$.
2. The server returns $`(\nu,\mathsf{dg},\mathsf{tag},c^{*},\pi_{ev})`$, where $`\pi_{ev}`$ is the evaluation proof.
3. The client is given the user input again. It makes three checks in order, and aborts at the first that fails.
   - It recomputes $\nu$, and checks that the server's $\nu$ and $\mathsf{tag}$ match.
   - It recomputes $d$, and verifies $`\pi_{ev}`$ for $`(\mathsf{pid},\mathsf{dg},\nu,d,c^{*})`$.
   - It computes the centered phase $f_J$ of $`c^{*}`$ under $s_0$ on $J$, and tests that $`\Vert f_J\Vert_{\infty}\le B_m`$ and $f_J\equiv(1,x)\pmod{p}$.

   It then sends $x$ and a trapdoor proof $m_3$ of the statement $`\Phi(\mathsf{cm},x,c^{*})`$: that $\mathsf{cm}$ opens to $s_0$, and that some integer vector congruent modulo $q_0$ to the phase on $J$ passes those two tests. The label is $(\mathrm{ses},\mathsf{pid},\mathsf{dg},\nu)$, and the randomness is $`\mathsf{PRF}(\mathsf{ak};\mathrm{coin},\nu,c^{*})`$.
4. The server now holds the *open proof* $`\pi^{\circ}=(\mathsf{rk},\nu,d,c^{*},\pi_{ev},m_3)`$. Its verifier recomputes $\mathsf{dg}$ from $\mathsf{rk}$, and checks the three proofs.

The open proof contains the keys, so it is large, and it links all the sessions of one client key. A *wrap* is a proof that verifies others in a circuit, and the *wrapped proof* is a zero-knowledge SNARK that an accepted $\pi^{\circ}$ exists for $x$. Its circuit computes the hashes that we modeled as oracles, which takes it outside the random-oracle model ([Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728)). So for it we make an *extraction assumption*: the wrap's extractor returns $\pi^{\circ}$ except with probability $`\delta_{wr}`$, and the bounds for the inner proofs still hold.

### Security

**Theorem 2 (delegated proving).** Assume the tools above and those of Section C, with the parameters of Lemma 5 and $`\epsilon_c<1`$. Let each $`\pi_{ev}`$ prove a single run, and let the run names, $\mathsf{pp}$ and the runs be chosen independently of $H$. Take $n_c$ clients, $n_k$ client keys and $N_q$ requests. In $`\varepsilon_{ev}`$, let $\epsilon$ be the largest error on the list of runs, and let $q_H$ count all queries to $H$ as in Lemma 8, including those of the setup. Each advantage is for an attacker that runs the whole game, evaluates $R$ on every user input and, where the proof extracts, runs the extractor. It sees at most $N_q$ pads under one key and $n_k+N_q$ trapdoor proofs. The error $`\delta_{\mathrm{ext}}`$ holds for a prefix that the prover chooses after its queries.

1. *Completeness and soundness.* A session on a true input, with an honest server that repeats a failed $`\pi_{ev}`$ with fresh randomness, succeeds except with probability $`\delta_{wf}+\varepsilon_{ev}+2\mathrm{Adv}_{\mathrm{prf}}`$. For the open proof,

   ```math
   \delta_k\le\varepsilon_{ev}+2\delta_{\mathrm{ext}}+\mathrm{Adv}_{\mathrm{bind}}+2^{-256}.
   ```

2. *Hiding.* There is a simulator that sets only $y_0$, and neither observes nor programs an oracle, with

   ```math
   \varepsilon\le(n_c+n_k)\mathrm{Adv}_{\mathrm{prf}}+\mathrm{Adv}_{G_0}+\mathrm{Adv}_{\mathrm{wi}}+\varepsilon_{ev}+n_k(\delta_{wf}+\mathrm{Adv}_{\mathrm{hide}}+\mathrm{Adv}_{\mathrm{cpa}}+\mathrm{Adv}_{\mathrm{pad}})+\frac{2N_q}{2^{256}}+\frac{N_q^2}{2^{257}}.
   ```

3. *Non-malleability.* For the open proof, with $\varepsilon$ taken at a running time that includes the extractor's,

   ```math
   \delta_{nm}\le\varepsilon+\varepsilon_{ev}+2\delta_{\mathrm{ext}}+n_k\mathrm{Adv}_{\mathrm{hide}}+3\mathrm{Adv}_{\mathrm{bind}}+2^{-256}.
   ```

4. *The client's work.* For every server and input, a session costs the client two pads, three hash passes over the input and $`e_p(\ell+\ell_{\nu})(1+o(1))`$ products modulo $p$, plus the decryption of $`c^{*}`$ on $J$, the rest of the verifier of Section C and the proof $m_3$. With succinct tools and wiring, these three are polynomial in $\lambda$, $n$, $\ell_x$, $M_0$, $\kappa$, the numbers of primes and keys, and $\log_2M$. The client uploads $`\ell+\ell_{\nu}+\ell_x`$ words and $m_3$.

5. *The wrapped proof.* Under the extraction assumption, parts (1) and (3) hold for the wrapped proof with $`\delta_{wr}`$ added. An honest wrapped proof can be simulated from $x$.

*Proof of (1).* The salt makes each attempt's challenges fresh, so by Theorem 1(3) the attempt is accepted except with probability $\epsilon_c+q_H2^{-256}$. By Lemma 8, the accepted statement is good except with probability $`\varepsilon_{ev}`$. Theorem 1(2) with the honest bounds then gives an $`f^{*}`$ of norm at most $`B_m<q_0/2`$. This is the centered phase, and it is congruent to $(1,x)$ on $J$. Replacing the two PRFs by random functions bounds the probability of bad keys.

For soundness, at most $2^{256}$ of the $2^{512}$ strings have a preimage under $G_0$, so we discard the event that $y_0$ does. Extract a witness of $\mathrm{WF}$ from $`\pi_{wf}`$, and $`(s'_0,f_J)`$ from $m_3$. Then $`s'_0=s_0`$, or binding is broken. Put $`\chi=f_{\chi}\bmod p`$ and $(x',w')=d-\mathsf{pad}(\chi,\nu)$.

The verifier recomputed the roots, so its verification counts in Lemma 8, and $`\pi_{ev}`$ and $`\pi_{wf}`$ concern the same $`(K,c_{\chi})`$. Except with probability $`\varepsilon_{ev}`$ the statement is good, and Theorem 1(2) gives an $`f^{*}`$ of norm at most $B^{\mathrm{cert}}$. On $J$, the vectors $`f^{*}`$ and $f_J$ are congruent modulo $q_0$ and differ by less than $q_0$, so they are equal. Hence $(\mathsf{b}',x')=(1,x)$ and $R(x,w')=1$.

*Proof of (2).* We cannot appeal to the security of the encryption while the client still decrypts. So the games first remove every use of the secrets from the client's replies. Call a user input *answered* under a key once step 1 has been run on it.

*Game 1.* Replace $\mathsf{PRF}(\mathrm{seed};\cdot)$, and then each $\mathsf{PRF}(\mathsf{ak};\cdot)$, by random functions.

*Game 2.* Step 3 aborts unless its user input has been answered and $(\mathsf{dg},\mathsf{tag})$ is the pair from the registration that was sent. In this game the nonce of an unanswered input and the tag of any other digest are independent of the view. So each such request would pass the real checks with probability at most $2\cdot 2^{-256}$, and the games are identical until one does. From here on, only roots that the client or the setup computed reach a verification, so every verification counts.

*Game 3.* Halt if two answered inputs of one key share $\nu$, which costs $N_q^2/2^{257}$. Now $`(\nu,c^{*})`$ determines the label, statement and witness of $m_3$. Distinct proofs have independent randomness, and repeats give the same bytes.

*Games 4 and 5.* Set $y_0=G_0(t)$ for a uniform $t$, and then make all the client's proofs with the witness $t$. The real witness is valid whenever the client makes a proof, so these cost $`\mathrm{Adv}_{G_0}`$ and $`\mathrm{Adv}_{\mathrm{wi}}`$.

*Game 6.* The client stops decrypting. Registration always succeeds, and once $`\pi_{ev}`$ verifies, the client continues if and only if $\mathsf{b}=1$. This is where verifying first pays off. Suppose that all keys meet the honest bounds, and that an accepted statement is good. Its roots are the exact ones of $\mathsf{dg}$ and $\mathsf{pid}$, and $(x',w')=(x,w)$. As in (1), $f_J$ is in range and congruent to $(\mathsf{b}',x)$, so the old rule and the new one agree. Lemma 8 covers all verifications at once, so the cost is $`n_k\delta_{wf}+\varepsilon_{ev}`$. Whether $`\pi_{ev}`$ is rejected depends only on $(\mathsf{pid},\mathsf{dg},\nu,d)$ and the server's message.

*Games 7, 8 and 9.* Commit to zero in $\mathsf{cm}$, whose salt is now used nowhere else. Then encrypt zero in $`c_{\chi}`$. The secrets now serve only to make $K$ and $`c_{\chi}`$, from which anyone can compute the roots in $\mathsf{dg}$. Finally, replace the pads by uniform vectors, since $\chi$ is used nowhere else and the nonces are distinct.

In Game 9 a new input gets a uniform $(\nu,d)$, and a repeated one gets its old reply. Step 3 uses only the earlier request that the leak names, the verdict, and $x$ if $\mathsf{b}=1$. This is the simulator.

*Proof of (3).* View $\mathcal{Z}$ and the simulator as one oracle machine. Call a prefix *fresh* if no proof by a client uses it, so that only $\mathcal{A}$ queries it. The prefix of $`m'_3`$ is fresh, because its statement contains $x'$. That of $`\pi'_{wf}`$ is fresh if $\mathsf{cm}'$ is no client's commitment. Discard the two events that extraction fails.

The event that extraction on a fresh prefix returns a preimage of $y_0$ can be computed from the view and queries of $\mathcal{A}$, which every reduction from Game 3 to Game 9 sees. It has probability at most $2^{-256}$ in Game 3, and so at most $2^{-256}+\varepsilon$ in Game 9. Discard it too.

If $\mathsf{cm}'$ is a client's commitment, then extraction from $`m'_3`$ opens it. An opening to a nonzero value breaks binding. For an opening to zero, switch all the clients' commitments to a fixed nonzero value, at a cost of $`n_k\mathrm{Adv}_{\mathrm{hide}}`$. The event can still be tested, and now breaks binding. If $\mathsf{cm}'$ is no client's, then both proofs yield real witnesses, and the argument of (1) applies.

*Proof of (4).* The three passes compute $\nu$ twice and hash $d$ once. The slots $(\nu,d)$ occur only in $`\mathsf{Res}_p`$, and linearly. So one claim on this clear table remains, and $d$ needs no transform. The decryption in step 3 computes $1+\ell_x$ coefficients modulo $q_0$. All lengths are fixed by $\mathsf{pid}$.

*Proof of (5).* The first claim is little more than the assumption, which supplies $\pi^{\circ}$ and the inner extractions. For the second, the honest server holds a witness, so the wrap's zero knowledge applies. ∎

### Using the theorem

Part (3) does not stop the server from reusing a statement that the client has proved, so $x$ must name the context in which it counts, which for a payment is the transaction's digest. Only the wrapped proof is fit to publish, because the open one links a client's payments. One circuit should wrap delegated and ordinary proofs alike, or the wrapped proof's format shows who delegated.

The first term of $\delta_k$ comes from the hash-based tools, and the others from extraction and binding, so soundness does not need the encryption to be secure. Hiding needs the soundness of the evaluation proof as well as the secrecy assumptions. In particular, if the client saves work by checking a wrap of $`\pi_{ev}`$, then its privacy too rests on the extraction assumption.

We expect the security bounds to carry over to joint proofs, with their $\epsilon$, since we used only that a run's own items are fine and that rejection is public. Part (4) would then need a wrap. With pinned keys, $`c_{\chi}`$ would be pinned too, the pins would go in $\mathsf{dg}$, and the certificate would have to open the same strings at the same pins. Both variants are sketches.

The pad is a parameter. Published ciphers over $`\mathbb{F}_p`$, such as Pasta by [Dobraunig et al.](https://eprint.iacr.org/2021/731), derive their matrices from the nonce with an extendable-output function. Those matrices would be further lifted constants, which the client recomputes or the server proves correct, and each product with one pays the norm $SB_d$. Neither part (4) nor Section G counts this.

## F. Why each clause is needed

Several details of our protocol look as if they could be dropped. The first three attacks below are on variants that drop one. The fourth works on the protocol as it stands, and stays within the leak that Theorem 2 allows.

**Proposition 10 (attacks on our protocol and its variants).**

1. If step 4 of the evaluation proof omits the primes of $P$, then for an operation with $qP\ge Q$ the server can have any output $c$ accepted.
2. Suppose that the client sends $x$ in step 1 of the session, and that $x$ holds a value computed from a secret key and an input that the server supplies. Then false sessions are an unlimited oracle for that value.
3. If $\nu$ is drawn as fresh randomness, then two clones that share a random source reveal the difference $(x,w)-(x',w')$ of their inputs.
4. Suppose that $w$ contains an entry fetched, at a secret position, from a database that the server holds, and that $R$ rejects a corrupted entry. Then the verdict can reveal a chosen bit of that position. If entries have two valid encodings, so can the leak of repeats.

*Proof.* (1) Take honest digits, and let $\Gamma_j$ be a random lift modulo $Q$ of $p^{-1}(\langle K_j,z\rangle-(qPc_j-Pb_j)/\theta)$. All residues modulo the primes of $Q$ and $Q_0$ vanish, and Lemma 5 applies because the lift's interval has length $Q\le qP$. (2) No check precedes step 1. (3) Equal nonces give equal pads. (4) The server corrupts the entries whose position has that bit set, or re-encodes them between two requests with the same $\eta$. ∎

The last of these is a selective-failure attack, of the kind that [Colombo et al.](https://eprint.iacr.org/2023/297) prevent with authenticated private information retrieval. Fetched data must be authenticated in that way or checked against a verified root, in either case with an outcome that does not depend on the hidden position. They must also have a unique encoding, or come with a fresh $\eta$.

### Sketches for three more clauses

*The factor $\theta=2$.* With $\xi=X^{n/h}$, the element $1-\xi$ divides the difference of any two monomial challenges, and its inverse is $(1+\xi+\cdots+\xi^{h-1})/2$. So with $\theta=1$, a server could add $qP$ times this inverse to one remainder and subtract it from another, and the halves would cancel in every fold. The trace test would not catch them either, since the factor $n$ in a trace of fourth powers clears the denominator 16. But each of the two outputs would move by $p$ times the inverse, whose nonzero coefficients $p/2$ are about $Q'/2$ modulo the odd $Q'$. In [a small test](../../code/zero-knowledge/encrypted-run-proofs/half_integers.out), such a pair passes the trace test and all 200 folds, and decrypts wrongly. With $\theta=2$ the same change leaves decryption correct.

*Constants that the run name fixes.* If the server may choose a plaintext constant, then even an honestly proved run can turn the client's abort into a threshold test on the phase. This is a reaction attack, like those of [Chillotti, Gama and Goubin](https://eprint.iacr.org/2016/1164), and [a small test](../../code/zero-knowledge/encrypted-run-proofs/chosen_constants.out) that models only the phases recovers a key of degree 32 in 1,320 requests. So data that change over time must enter as lifted constants, or through a header that the client verifies in every session. The header must certify their norm, and be part of the label and of the input that gives $\nu$.

*The tag.* If it did not bind $\mathsf{dg}$ to $\mathsf{ak}$, the server could present another registration and prove a run on that. The client would then decrypt a ciphertext unrelated to its own keys.

## G. Parameters and costs

We take $n=2^{15}$, $p=65537$, $k=2$, $D=3$ digits, 30-bit words and $T=\lceil qP/8S\rceil$. The shortness test is the one with fourth powers, so $\varphi_1=2^{3.5}\varphi_0$. For 16 batches and $\epsilon_c=2^{-7}$, the tail parameter $x$ of Lemma 5 is 26 to 29. [A short script](../../code/zero-knowledge/encrypted-run-proofs/parameters.py) computes the slacks, the added bits per level and the last switch. For median norms it treats the embeddings as Gaussian.

### Slack and moduli

| Folds and items | $\kappa$ | $M_0$ | $\log_2S$ | Top bits | $\log_2Q_0$ | Added bits per level |
| --- | --- | --- | --- | --- | --- | --- |
| Ternary, keyed | 128 | 5,000 | 10.6 | 13.6 | 148.8 | 3.2 |
| Monomial with $h=128$, keyed | 16 | 500 | 16.5 | 19.5 | 195.3 | 4.2 |
| Monomial with $h=128$, key-free | 16 | 256 | 16.0 | 19.0 | 191.4 | 4.2 |

The last column compares the proved bound on a remainder, $T\beta+SB_r$, with the median norm of a centered one. The fourth powers lose 2.3 of these bits, the random lifts and the low part 0.9, and the monomial folds, which take $\theta=2$, one more. A trace of squares would lose 5.8 bits in place of the 2.3, and sixth or eighth powers 1.7 or 1.2, with the constants of Lemma 5. Even an exact range check on each coefficient loses 6.0, because it must allow for all the coefficients lining up in one embedding.

The special modulus grows by $\log_2S$ bits, plus those of the *certificate's slack*, which is the ratio of the certified bound on a key's noise to its median norm. At a ratio of $2^7$ the total is less than one word. Lifted constants pay the folds' slack in full. Their norm is $2^{35.6}$ to $2^{41.3}$, against $2^{29.3}$ for the worst centered lift.

### The soundness error

We aim at a round-by-round error of $2^{-128}$, which is [profile P1](../../conventions.md#security-bounds), and the folds give exactly that. For the table commitment we take unique decoding at rate 1/2, so that $\Lambda=1$, with 309 queries. Joining $G=32$ rows needs primes that are 1 modulo $2^{21}$. There are 39 such primes between $2^{28}$ and $2^{30}$, with 1,144 bits in all, and our chains need at most 868 bits and 196 for $Q_0$.

With extensions of degree $e=5$ the sumcheck term is at most $2^{-134}$. But the commitment's proximity term, about $`2^{21}/|\mathbb{E}_t|`$, is $2^{-119}$ to $2^{-129}$, so we need $e=6$ or grinding. The 23-bit prime of the last switch, which is in every ciphertext's modulus until then, needs $e=7$ and allows only $G=16$. The plaintext modulus needs $e_p=9$.

### The last switch

Take $q=7\cdot 2^{20}+1$, $q_0=483\cdot 2^{21}+1$ and six digits in the radix $`\Delta_{*}=2^9`$, and let the incoming phase have $|f|\le 2^{49}$. The output key $s_0$ is ternary and lies in the subring of degree 2,048. If the certificate tests this exactly, then $A_0=2048$. The key's noise has standard deviation 3.2, and so a median norm of $2^{10.8}$.

In units of $p$, Lemma 1 gives $B^{\mathrm{hon}}\approx 2{,}500$ for an honest bound of four times that median, so we can take $B_m=4{,}096$. At a certificate's slack of $2^7$ we get $B^{\mathrm{cert}}+B_m\approx 15{,}200$, just under $q_0/p\approx 15{,}455$. A slack of $2^8$ is too large. The direct item's range checks cover 3.3 million bits.

### Levels

After a product the bound $B$ becomes $B^2/q+\nu_{\mathrm{op}}$, which stays at $2\nu_{\mathrm{op}}$ when $q=4\nu_{\mathrm{op}}$. With median norms for the remainder and for a ternary secret, this gives 34.3 bits per level when nothing is proved. The proof adds the 3.2 or 4.2 bits above.

The certified bound on $|s|$ multiplies the remainder too. A range check on a ternary $s$ would lose 5.5 bits per level, and a trace test loses 2.3. Even an exact test loses 1.6 if honest keys must pass except with probability $2^{-128}$. The certificate should therefore bound $|s|$ tightly. We take one that runs the trace test on $s$, so a level has 39.8 bits with ternary folds and 40.8 with monomial ones. The test's threshold is twice the mean trace, and a key that fails it is not redrawn, so this failure counts in $`\delta_{wf}`$. Markov's inequality bounds it only by $1/2$, and with Gaussian embeddings we estimate it at $2^{-245}$. Below the levels lie the 52.7 bits of the last switch.

For ternary secrets and 128 bits of classical security, the guidelines of [Bossuat et al.](https://eprint.iacr.org/2024/463) allow 868 bits at degree $2^{15}$. That holds 14 levels with three digits, in 830 or 854 bits, and 17 or 18 levels with ten digits. These counts take each level's modulus at its exact size, as one prime of about 40 bits. With primes of 28 to 30 bits, a level takes one prime or two, at 43 or 44 bits on average. With $P$ sized as above for digits of equal size, the last bound at $2^{49}$ and primes of every size in that range, [we compute](../../code/zero-knowledge/encrypted-run-proofs/cost_model.out) that 14 levels then need about 890 or 920 bits. So 13 levels fit, or 15 to 16 with ten digits, and the server's ratios with folds move by less than 10%. Most of our 39 primes exceed 29 bits, which costs the monomial chain of 13 levels and the ternary one of 16 a level each: they need 28 primes above the last switch, and the smallest 28 bring the modulus to 868.1 bits.

At degree 2,048 the guidelines allow 53 bits, and the output key's modulus has 52.7. [Our estimator](../../code/shared/lattice_size.py) gives block sizes of 333 and 349 for 854 and 52.7 bits, below the 423 of ML-DSA-44. That is about 100 bits by core-SVP, a more conservative count than theirs. We also price chains of 7 levels, whose moduli have 459 or 474 bits at exact sizes.

### The generic argument

The cost $\gamma$ depends on how $\mathsf{GA}$ ties one integer vector to claims modulo many primes. Here is a sketch of the instance that we price. The server commits to the vector in 15-bit limbs, over one prime field of 100 bits, with challenges from its quadratic extension.

- *Ranges.* The lookup argument of [Papini and Haböck](https://eprint.iacr.org/2023/1284) shows that every limb has 15 bits.
- *Claims modulo $t$.* Such a claim is a sum over the limbs, whose weight is a product of two elements of $`\mathbb{E}_t`$, one for the fold and the limb's place, and one for the coefficient. Lift the coordinates of both to centered integers. The server sends the $e^2$ integer sums that result, for each group of $2^{25}$ limbs, as elements of the large field, and one sumcheck there checks them all. Each true sum is below $2^{29+29+15+25}$ in size, so it is the centered lift of the element sent, and the verifier combines these lifts modulo $t$.
- *Shortness.* The test with fourth powers runs on the top limb of each entry, modulo the primes of $Q_0$, as for $\rho$. The top limb is scaled to hold eight standard deviations of a folded coefficient. The lower limbs are centered, and their ranges must together span only one unit of the top limb. They then add under 1% to $\varphi_1$, the chance that any honest fold overflows is about $2^{-16}$, which adds to $\epsilon_c$, and the trace stays below $2^{129}$.

With [timed kernels](../../code/zero-knowledge/private-server-proving/wide.out), a limb costs 340 to 370 cycles, half of them for its range. A preimage has about as many bits per coefficient as $Q$ and twice $qP$ together. This gives $\gamma=25$ to 34, in operations of the unproved chain.

### The server

We estimate the server's time by summing the costs of its inner loops over a chain of products, with full batches, $e=6$ and moduli counted in fractions of words. The times come from [AVX-512 kernels](../../code/zero-knowledge/encrypted-run-proofs/server_kernels.c) on one core of a Xeon Platinum 8488C, converted at a nominal 3 GHz, and [the model's output](../../code/zero-knowledge/encrypted-run-proofs/cost_model.out) lists all the figures below.

| Step | Cycles per word |
| --- | --- |
| 128 ternary folds; 16 monomial folds | 6.2; 5.9 |
| Reed–Solomon encoding; joining rows; hashing | 13.8; 5.4; 3.1 |
| Summing words with weights in $`\mathbb{E}_t`$ | 1.4 |
| The same for products of two words | 2.3 |
| A product in $`\mathbb{E}_t`$ | 12.0 |
| A transform and a trace of fourth powers | 6.8 |
| Opening a committed word | 13.8 |

Joining and opening are counted from the other rows. The sumchecks have the ordinary rounds of Lemma 7, and the server computes the first few from products of words, as [Bagad, Dao, Domb and Thaler](https://eprint.iacr.org/2025/1117) do. A product with its key switch and rescaling is counted from its transforms and scaled to timed key switches. Without a proof, it takes 1,550 cycles per coefficient at the top of 14 levels and 773 at the top of 7, or $5.1\cdot 10^7$ and $2.5\cdot 10^7$ cycles per operation. The model charges one draw for each remainder. Theorem 1(3) allows two on average, which would add 0.1 to 0.2 to the keyed ratios.

Here is the server's time as a multiple of evaluation alone. That means BGV on the same chain, at 34.3 bits per level.

| Folds and items | 14 levels | 7 levels |
| --- | --- | --- |
| Ternary, keyed | 4.8 | 6.0 |
| Monomial, keyed | 5.6 | 7.2 |
| Monomial, key-free, in joint proofs | 12.0 | 14.3 |
| No folds: range checks at 42.6 bits per level | 27 (13 levels) | 29 |

Of the 4.8, evaluation at the larger moduli takes 1.4, the commitments 1.1, the sumchecks 1.4, the generic argument 0.7 and the folds 0.2. For comparison, [Peshawaria, Liu, Fisch and Tromer](https://eprint.iacr.org/2025/2285) give 5.5 to 66 for their prover under encryption, which has a designated verifier. Their low end is for circuits made mostly of products, with most gates at the top level.

Our lower ratios need a large job from one client. Full keyed batches on 7 levels take $3.7\cdot 10^{12}$ cycles with ternary folds, and $4.4\cdot 10^{11}$ with monomial ones. [Our other route](private-server-proving.md) sets the server a target of $3\cdot 10^{10}$ cycles, or ten core-seconds, which it does not meet either. Here that much time buys about 190 operations at the top of that chain, too few for one keyed batch, or about 90 in key-free batches shared with other clients.

A large job also needs much memory, which the model does not price. The folds are drawn only after the whole run is committed, so until then the server keeps every preimage, and it keeps every committed row until the openings. At four bytes a word, full keyed batches on 7 and 14 levels have 10 and 29 GB of preimages with monomial folds, and 93 and 285 GB with ternary ones. The rows take about as much again, and their codewords twice that. A server that regenerates the preimages from a seed evaluates the run twice, which adds 1.4 to 1.5 to its ratio.

The table leaves out two costs. Each run pays for its direct item, about 2.7 unproved operations at the top of the 7-level chain, and for each lift item, about 1.5. And a run for Theorem 2 ends with automorphisms, to merge all slots into one verdict and move the result to coefficients. These use about $\log_2n=15$ keys. With just one operation each, in small batches at the lowest level, they cost as much as 510 average unproved operations, beside the 3,500 of seven full monomial batches. Key-free batches shared with other clients would spread this cost, but they need a joint proof, which Theorem 2 does not cover.

### The size of the proof

The queries open 0.9% of all committed words, or 0.03% with 32 rows joined. That is still linear in the run: for full batches on 7 levels the first openings of the table commitments take 6.3 MB with monomial folds and 32 MB with ternary ones. The later rounds run on one combined codeword over $`\mathbb{E}_t`$ per prime. We estimate them at 0.34 MB per prime, or 7.8 and 7.0 MB more, and the openings of the generic argument come on top. So in practice the server would make two wraps, one for the client and one for the public, and neither is in the ratios. We assume 30,000 cycles per hash call in a circuit. [Our wide aggregation prover](../short-proofs/wide-aggregation-level.md) spends about 20,000, or 10 ms on 1,520 calls. Just hashing the table commitments' openings then costs a wrap $6.6\cdot 10^9$ or $1.8\cdot 10^{10}$ cycles, before its arithmetic modulo our primes.

The verifier of an open proof also rebuilds the roots of the keys. With 16 keys, one for products and 15 for automorphisms, a wrap hashes 0.4 GB of codewords for 7 levels and 0.7 GB for 14. That takes $1.9\cdot 10^{11}$ or $3.4\cdot 10^{11}$ cycles, before we count the encoding and the certificate. Given an inner wrap of its own, it is paid once per registration. Only the unproved variant with pinned keys avoids it.

### The client

We [built the proof $m_3$](../../code/zero-knowledge/private-server-proving/client-proofs/) in [our hash-based wallet proof](../short-proofs/blake3-leaf-proof.md), for the last switch above and 17 output words: the verdict and a 256-bit $x$. The circuit makes 10 hash calls, and 91 more blocks of gates add up the phases. The proof takes 65 million cycles at 65 kB, or 92 million at 57 kB, and laying out the circuit for the session's ciphertext takes 60 or 55 million more. The circuit's digest also covers the system's fixed matrices, which can be hashed once for all sessions. The proof uses that system's own trapdoor in place of the one with $G_0$, for which Theorem 2 is proved. Its target is fixed and is assumed to have a preimage, so soundness rests on nobody finding one, and the simulator needs one as advice. Theorem 2 also takes perfectly complete proofs whose calls all start with the prefix. The wallet proof can abort, with probability below $2^{-184}$ for uniform challenges, and its calls for its trees do not start with the prefix, so our proof of part (3) does not cover it. The client must also verify a wrap of the evaluation proof. If the exponents in $J$ agree modulo 16, the index of the subring that holds $s_0$, the wrap need expose only what the phase on $J$ reads: 17 coefficients of $`c_0^{*}`$ and a subring component of $`c_1^{*}`$, which [take](../../code/zero-knowledge/encrypted-run-proofs/cost_model.out) 7.7 kB of the output ciphertext's 246 kB.

Registration sends 0.09 GB for 7 levels and 0.17 GB for 14, with the uniform halves of the keys expanded from a seed. Theorem 2 takes those halves to be uniform. If a random oracle of its own expands a 256-bit seed for each client key, then the reduction of Game 8 programs it, which adds $`n_kq'2^{-256}`$ to $\varepsilon$ for $q'$ queries in all. The simulator still programs nothing.

The keys' exact roots take $1.1\cdot 10^9$ and $2.0\cdot 10^9$ cycles, and the certificate comes on top. A generic hash-based proof gives one in time polynomial in the size of the keys. For a closely related task, [Hwang, Lee, Seo and Song](https://eprint.iacr.org/2024/1879) prove 274 MB of key shares well formed in 921 s, at $n=2^{15}$, with a lattice commitment.

### Why a spend does not fit

Suppose that the witness has $m$ words that must be bits, and view the verdict as a polynomial in those words, with the rest of a true input fixed. By the Chevalley–Warning theorem, in the form of Warning's second theorem, a verdict of degree $`m'<m`$ that accepts one point accepts at least $p^{m-m'}$. Ours accepts at most $2^m$, and $p>2^{16}$, so its degree is at least $15m/16$. A level at most doubles the degree. A product with a lifted constant raises it by only one, and its norm costs about as many bits as a level, so we count it as one.

Take [a spend of 74 BLAKE3 compressions](../short-proofs/standalone-leaf-proof.md). One compression has a depth of hundreds of gates, so the client would have to upload the output of every AND gate for the run to check. Then $m$ is [about 770,000](../../code/zero-knowledge/encrypted-run-proofs/cost_model.out), the upload is 1.6 MB, and the verdict alone needs 20 levels. The direct circuit, which raises each check to the power $p-1$ and multiplies, needs 37. The pad comes on top. Even the $2^{15}$ input bits alone would need 15 levels. Taking $p=2$ is no way out, since this ring has no slots modulo 2. A randomized test with hashed challenges is not subject to this bound, but Theorem 2 does not cover one.

Nor would a client that uses our wallet proof gain if a spend did fit. The shapes that hold $m_3$ have room for 101 hash calls. So a direct proof of those 74 calls takes no longer than $m_3$, needs no layout for each session, and has about the same length.

## H. The client's state

The client keeps nothing between sessions. Its seed regenerates $\mathsf{rk}$, $\mathsf{dg}$ and the tag byte for byte, and losing the user input only cancels the session. The price of deriving everything from the seed is that there is no forward secrecy.

It is tempting to keep nothing within a session either, and to fetch part of $w$ again in step 3. That exposes our client to the attack of Proposition 10(4). A server that swaps half of the database between the two fetches sees an abort exactly when the selected entry has changed. It thus finds the position in logarithmically many replays of one true session. Checking only the selected entry's Merkle path does not help, because that check aborts just as visibly. Theorem 2(2) still holds, since its leak contains this bit. So the precautions of Section F apply at both of the client's steps.
