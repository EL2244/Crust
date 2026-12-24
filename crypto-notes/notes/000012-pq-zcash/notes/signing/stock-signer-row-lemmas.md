# Constraints that verify a standard ML-DSA-87 signature

This page continues [ML-DSA-87 inside the proof](stock-mldsa-proof.md), which we call the main page. There a *device*, which holds the seed and approves payments, makes an ordinary FIPS 204 signature. Its *host*, the untrusted computer that drives it, hides the key and the signature by verifying them inside a recursive proof. Here we describe the constraints that do so, and prove what they imply. There are three questions.

**Does a witness give a signature?** Our proofs work over binary fields, and ML-DSA works modulo a prime. We check ranges and hashes on bits, and do the arithmetic in the exponent of a field element. Under a correctly expanded key, any solution gives a string that the standard's own verifier accepts (Lemma KF in Section 2). That lets the main page rely on the unforgeability of ML-DSA as it stands.

**Can the recursion carry the new constraints?** A recursive step postpones reading its children's constraints, and passes up a claim about them instead. The new constraints add one 24-byte value to that claim, and Section 3 shows that a false claim stays false all the way to the top, where the validator catches it.

**Must the circuit check the key's matrix?** ML-DSA expands a short public key into a large matrix. *Form X* of our circuit proves that expansion (Section 4). *Form Y*, which we describe first, hashes whatever matrix it is given. This is enough, because an honest device has hashed its own matrix in advance, and a malicious member of a shared account who enrolls nonsense gives away only its own vote (Lemma M in Section 5).

The lemmas are about the constraints as described here. That a program's circuit consists of them is a hypothesis, *correct circuits*. For [our circuit](../../code/signing/stock-signer-row-lemmas/) it is tested against two implementations of FIPS 204, and not proved. To get witnesses from accepted proofs we assume extraction, for classical attackers.

[Note 000001](../../../000001-threshold-ml-dsa/ideas/aggregate/proving-mldsa.md) proves the same verification for batches of ML-DSA-65 signatures under registered public keys, in its aggregate Moraine. It too commits to bits over binary fields, reads UseHint from low bits by $32\gamma_2\equiv-1$, cuts SampleInBall short and adds integers in the exponent. There the matrices are committed in advance, outside the proof. Here there is one signature, and its key is hidden.

## 1. The circuits

Our *base* is the 81 kB variant of [the recursive design](../systems/recursive-design.md), one of our experimental ledgers. That ledger checks sums and signatures inside hash-based proofs that anyone can merge, and the variant is named for the size of the proof that a wallet uploads. We use the notation of [its proof format](../recursion/self-verifying-proof-format.md) and [its relations](../recursion/self-verifying-proof-relations.md), where $H_i$ is the ledger's hash under tag $i$. Names in brackets, such as [66], are checks in Appendix A of [its specification](../systems/recursive-design-specification.md).

The base has a *registry* of 16 circuits, each with a number, its *id*. A circuit has a *slot* for each proof that it verifies, its *child*, and the slot lists the ids allowed there. Each circuit also has a *rank*, a number that no child's may exceed. Three circuits, `null`, `sgx` and `rl`, collect a payment's signatures.

The new registry, ST, removes their hash-based signature checks and adds a seventeenth circuit, `ml`, which verifies one ML-DSA signature. It has an id below 32, the lowest rank and no children, and it does not hide its witness. Like the others, it is sized for 132 bits of soundness per round with an ideal hash. Each signature check becomes a slot for `ml`:

| Circuit | First slot | Second slot |
|-|-|-|
| `null` | `ml` | `ml` |
| `sgx` | `null` or `sgx` | `ml` |
| `rl` | the set $P'$ of Section 2 of the proof format | `ml` |

An account's keys are the leaves of a Merkle tree, and a position in that list is a *seat*. A leaf names its ML-DSA key by a salted 32-byte digest, the *leaf word* $\mathsf{lw}$. To check a signature on a 32-byte message $y$, a circuit compares its child's output with $`H_{1033}(\mathsf{lw},y)`$.

## 2. The signature region

Recall how ML-DSA-87 verifies. It works in $`R_q=\mathbb{Z}_q[X]/(X^{256}+1)`$, with $q=8380417=2^{23}-2^{13}+1$. A public key $\mathsf{pk}$ is a seed $\rho$, which expands to an $8\times 7$ matrix $\mathbf{A}$, and a vector $t_1$. Its 64-byte hash is $\mathsf{tr}$, and we put $t'=-2^{13}t_1$. Given a signature $(\tilde c,z,h)$, the verifier hashes $\mathsf{tr}$ and the message to $\mu$, and computes

```math
c=\mathrm{SampleInBall}(\tilde c),\qquad r=\mathbf{A}z+t'c,\qquad w_1=\mathrm{UseHint}(h,r).
```

It accepts if $z$ is short, the *hint* $h$ has at most 75 ones, and $\mu$ and $w_1$ hash to $\tilde c$.

A witness in our proof system is a table of 64-bit *words*, cut into *blocks* that each have room for one hash call. In `ml`, 215 blocks obey other constraints instead, and form the *signature region* Q. Its constraints are those of Appendix E.2 of [the standard-parts design](../systems/standard-parts-design.md). A *bit constraint* says that one word is the AND of two others, where all three are linear in the region's bits. *Product constraints* do the ring arithmetic. Integers are stored in *planes*, one for each bit position, so that a bit constraint acts on 64 coefficients at once.

Further constraints, the *glue*, tie some words of Q to the rest of the circuit. These are a word of all ones, $\mathsf{tr}$, the message $y$, a context word $\mathsf{cx}$, and the 5,888 words $E$ of the expanded key. The prover chooses the others, of which $z$, a vector $v$ and 128 marks $\mathsf{rej}$ are inputs and the rest are intermediate values.

The words $E$ hold $8\times 8\times 256$ entries of 23 bits. An entry $x$ in column $j$ is read as $(x\oplus N_j)-N_j$ modulo $q$, for a constant $N_j$. So every string $E$ reads as some matrix $[\mathbf{A}\mid t']$, in the NTT domain. Appendix E.1 of the standard-parts design gives the constants, and the encoding $\mathrm{Exp}(\mathsf{pk})$ of a real key.

### Ranges and hints

To compare a number with a bound, add a constant and look at the last carry. The next two lemmas do this for a signed integer $x$, stored as $x+2^n$. Let $s$ be the complement of the top bit, so that $s=1$ just when $`x<0`$. XORing $s$ into the other bits gives $m=x$ or $m=-x-1$, and in both cases $\lvert x\rvert=m+s$.

**Lemma Z (range of $z$).** Store a coefficient as $z+2^{19}$, in 20 planes. The sum $m+s+120$ has no carry out of bit 18 if and only if $\lvert z\rvert\le 2^{19}-121$, which is the standard's test.

This is Lemma A1(c) of [the lemmas on ranges and sampling](../recursion/sampling-folding-encoding-lemmas.md).

UseHint looks harder. With $\gamma_2=(q-1)/32$, it rounds a coefficient $r$ to a multiple of $2\gamma_2$ and returns the multiplier modulo 16. If the hint bit is set, it rounds the other way. But $32\gamma_2\equiv-1 \pmod q$, so multiplying by $-16$ moves the multiplier into the low four bits.

Take $r=3\cdot 2\gamma_2+5$, which rounds to 3, or to 4 with a hint. Then $-16r\equiv 3-16\cdot 5=-77$, which is 3 modulo 16. The other representative in $[-q,q)$ is $q-77$, and since $q\equiv 1\pmod{16}$, that is 4 modulo 16. So the prover supplies a representative $v$, and its choice between the two is the hint.

**Lemma H (hints).** Store a coefficient as $v+2^{23}$, in 24 planes. The test $m\le 2^{23}-2^{13}$ holds if and only if $`-q\le v<q`$, and the flag $`h=[\,m+s>2^{22}-2^{12}\,]`$ is set if and only if $\lvert v\rvert>16\gamma_2$. For each residue $r$, exactly two $v$ in that range have $v\equiv-16r\pmod q$, one with each value of $h$. Both satisfy $\mathrm{UseHint}(h,r)=v\bmod 16$, so $w_1$ is the low four planes.

The comparisons and the planes are Lemma A1(d) of the same page. The rest is Lemma 3(a) of [hidden standard signatures](hidden-stock-signatures.md), applied to $-v$.

**Lemma W (weight).** The weight constraints hold if and only if at most 75 of the 2,048 flags are set.

*Proof.* The flags fill 32 words. Full adders sum these words at each bit position, and then sum the 64 positions in three rounds of four. The adders are exact, so they give the count $n\le 2048$ on 12 bits. The last constraint asks that bit 12 of $n+2^{12}-76$ be clear. This sum is below $2^{13}$, so the bit is clear just when $n\le 75$. ∎

### Hashing and sampling

The circuit does not take $\tilde c$ as an input. It computes $\tilde c$ from $w_1$, so the verifier's final comparison holds by construction.

**Lemma K (Keccak).** The constraints of a Keccak-f permutation have exactly one solution for each input, and its output is the permutation's. Eleven permutations give

```math
\mu=\mathrm{SHAKE256}(\mathsf{tr}\,\Vert\,\mathsf{cx}\,\Vert\,y),\qquad \tilde c=\mathrm{SHAKE256}(\mu\,\Vert\,\mathrm{w1Encode}(w_1)),
```

of 64 bytes each, and the first 136 bytes of $\mathrm{SHAKE256}(\tilde c)$.

*Proof.* Apart from its step $\chi$, a round only XORs, rotates and adds a constant. Hence a round is 25 bit constraints, each defining one output word. The padding and the initial capacity are constants. The three hashes take one, nine and one permutations. ∎

SampleInBall takes its signs from eight of those 136 bytes, and then picks 60 positions by rejection sampling. The marks $\mathsf{rej}$ say which of the other 128 bytes it rejects. Bytes after the last that it reads stay unmarked.

**Lemma B (SampleInBall).** The sampler's constraints have a solution if and only if SampleInBall accepts 60 of the 128 bytes. They then fix $\mathsf{rej}$, and output $c+1$, coefficient by coefficient, for $c=\mathrm{SampleInBall}(\tilde c)$.

This is Lemma A2 of [the lemmas on ranges and sampling](../recursion/sampling-folding-encoding-lemmas.md).

### The ring equation

It remains to check that $v\equiv-16r$. Adding integers bit by bit is costly, but a binary field can add them in the exponent, since $g^ag^b=g^{a+b}$. Let $g$ generate the multiplicative group of $`\mathbb{F}_{2^{64}}`$ or $`\mathbb{F}_{2^{192}}`$. A product constraint equates two products of powers of $g$, whose factors are selected by bits of the witness, with the help of bit constraints. Only the order of $g$ matters, and no hardness assumption enters. [Binius64](https://www.binius.xyz/blueprint/) multiplies integers in a similar way. The next two lemmas are Lemmas 8 and 9 of [the page on product constraints](product-lane-signature-proof.md), for a hidden matrix and with the widths given there. We take $w=2\gamma_2v$ in Lemma 9. Since $16\cdot 2\gamma_2\equiv-1$, its equation $\mathbf{A}z+t'c=w$ is equivalent to ours.

**Lemma G (integers in the exponent).** Take a product constraint, and suppose that the bit constraints and the earlier product constraints hold. If it defines a new field element, it forces that element to be the intended power of $g$. Otherwise each side is $g$ raised to a sum of integers. If the two sums differ by less than the order of $g$, the constraint holds if and only if they are equal. Over $`\mathbb{F}_{2^{192}}`$, one exponent can hold four sums in 32-bit parts. If every part lies in $[0,2^{32})$ on both sides, the constraint holds if and only if all four pairs are equal.

**Lemma R′ (ring equation).** Whatever bits $z$, $c$, $v$ and $E$ hold, these constraints imply

```math
16(\mathbf{A}z+t'c)+v=0\quad\text{in }R_q,
```

where $[\mathbf{A}\mid t']$ is the reading of $E$. Conversely, they have a solution if this equation holds.

The constraints compute the NTTs in the exponent, and multiply a transformed coefficient $\varepsilon$ by an entry of the key by raising $g^\varepsilon$ to that entry. Nothing can wrap around: over $`\mathbb{F}_{2^{64}}`$, for example, the two sums differ by less than $2^{56}$, against an order of $2^{64}-1$.

### From a witness to a signature

In the standard's pure mode, the message follows a zero byte, the length of a context string and that string. Our context $\mathsf{ctx}$ has six bytes, so this prefix is the single word $`\mathsf{cx}=0\,\Vert\,6\,\Vert\,\mathsf{ctx}`$. Words are read as bytes in little-endian order. From here on, a *solution* of a region has this $\mathsf{cx}$ and the word of all ones.

The region Q consists of the constraints of Lemmas Z, H, W, K, B and R′, wired as follows. Lemma Z is applied to each of the $7\times 256$ coefficients of $z$, and Lemma H to each of the $8\times 256$ coefficients of $v$. Lemma W counts the flags of H. The second hash of K reads $w_1$ from the low four planes of $v$, with plane $b$ of coefficient $n$ of polynomial $i$ at bit $1024i+4n+b$. The sampler of B reads the third hash. The constraints of R′ read the planes of $z$ and $v$, the two planes that B outputs, and $E$. They include the bit constraints that commit the products of the bits in each digit. They use the butterflies of the standard's NTT, and the entry of $E$ at bit $l$ of the words $(i,j,u,\cdot)$ meets coordinate $4l+u$ of its output.

Algorithm numbers are those of FIPS 204, which [note 000014 transcribes in Lean](../../../000014-standards/lean/Standards/Fips204.lean) under the same numbers. $\mathrm{Verify}$ is Algorithm 3, which calls Algorithm 8. The algorithms sample without a bound, though Appendix C lets an implementation stop past stated minimums (221 bytes for SampleInBall, against our 136). We read them as unbounded, and call a string $\mathsf{pk}$ of 2,592 bytes a *key* if ExpandA stops on its first 32 bytes. It need not come from key generation. $\mathrm{Exp}(\mathsf{pk})$ is defined for every key.

One fact serves both directions. Let $(\rho,t_1)$ be the decoding of a key, let $\mathbf{A}$ be the matrix whose NTT is $\mathrm{ExpandA}(\rho)$, and let $t'=-2^{13}t_1$.

**Lemma E (the reading of a key).** The reading of $\mathrm{Exp}(\mathsf{pk})$ is $[\mathbf{A}\mid t']$. For all $z$ and $c$, the vector $`w'_{\mathrm{approx}}`$ of Algorithm 8 is $\mathbf{A}z+t'c$ in $R_q^8$.

*Proof.* An entry of $\mathrm{Exp}(\mathsf{pk})$ in column $j$ is $s\oplus N_j$, where $s=(Y+N_j)\bmod q$ and $Y$ is coordinate $4l+u$ of an entry of $\mathrm{ExpandA}(\rho)$, or of $\mathrm{NTT}(t')$ in the last column. Both $s$ and $N_j$ have 23 bits. The entry reads as $s-N_j\equiv Y\pmod q$, at the same coordinate. The NTT of Algorithm 41 is a ring isomorphism from $R_q$ onto $`\mathbb{Z}_q^{256}`$, with Algorithm 42 as its inverse. So the standard's $`\mathrm{NTT}^{-1}(\hat{\mathbf{A}}\circ\mathrm{NTT}(z)-\mathrm{NTT}(c)\circ\mathrm{NTT}(2^{13}t_1))`$ is $\mathbf{A}z-2^{13}ct_1$. ∎

**Lemma KF (a witness gives a signature).** Let $\mathsf{pk}$ be a key. Take a solution of Q with $\mathsf{tr}=\mathrm{SHAKE256}(\mathsf{pk})$, whose words $E$ have the same reading as $\mathrm{Exp}(\mathsf{pk})$. Let $h$ be its flags and $\tilde c$ its second hash. Then $\mathrm{Verify}(\mathsf{pk},y,\sigma,\mathsf{ctx})$ accepts $\sigma=\mathrm{sigEncode}(\tilde c,z,h)$.

*Proof.* We follow the verifier's steps, and show that each value it computes is the solution's.

*The message.* The context is shorter than 256 bytes, so Algorithm 3 calls Algorithm 8 on $`M'=0\,\Vert\,6\,\Vert\,\mathsf{ctx}\,\Vert\,y=\mathsf{cx}\,\Vert\,y`$.

*Decoding.* By Lemma Z, every coefficient has $\lvert z\rvert\le 2^{19}-121$, which is below $\gamma_1=2^{19}$. By Lemma W, $h$ has at most $\omega=75$ ones. So $\sigma$ is defined, has the 4,627 bytes of a signature, and decodes to $(\tilde c,z,h)$, by Lemma 4 of [hidden standard signatures](hidden-stock-signatures.md). In particular the hint is not refused.

*The digest $\mu$.* The verifier hashes $\mathsf{pk}$ to the solution's $\mathsf{tr}$, by hypothesis. It then hashes $`\mathsf{tr}\,\Vert\,M'`$, which by Lemma K gives the solution's $\mu$.

*The challenge.* By Lemma K, the sampler's constraints read the first 136 bytes of $\mathrm{SHAKE256}(\tilde c)$, the stream of Algorithm 29. They have a solution, so by Lemma B that algorithm stops within these bytes, and its output is the $c$ that the ring constraints read.

*The high bits.* Put $r=\mathbf{A}z+t'c$, which by Lemma E is the verifier's $`w'_{\mathrm{approx}}`$. The reading of $E$ is $[\mathbf{A}\mid t']$, by hypothesis and Lemma E. So Lemma R′ gives $v\equiv-16r\pmod q$ in every coefficient. By Lemma H, each coefficient of $v$ lies in $[-q,q)$, and with its flag satisfies $\mathrm{UseHint}(h,r)=v\bmod 16$. Hence the verifier's $w_1'$ is the low four planes of $v$.

*The two tests.* At $\gamma_2=(q-1)/32$, Algorithm 28 packs each coefficient of $w_1'$ in four bits, lowest first, in the order in which the second hash reads the planes. So the verifier hashes the same 1,088 bytes as the solution, and by Lemma K gets $\tilde c'=\tilde c$. The norm of $z$ is taken on centered residues. Since $`\lvert z\rvert<q/2`$, these are the integers $z$, and $`2^{19}-121<\gamma_1-\beta`$ for $\beta=120$. Both tests pass. ∎

Let Out be the set of strings whose first 64 bytes $\tilde c$ make SampleInBall read more than 136 bytes.

**Lemma KC (a signature gives a witness).** Let $\mathrm{Verify}(\mathsf{pk},y,\sigma,\mathsf{ctx})$ accept, for a string $\mathsf{pk}$ of 2,592 bytes, a 32-byte $y$ and $\sigma\notin\mathrm{Out}$. Then $\mathsf{pk}$ is a key, and Q has a solution with this $y$, with $\mathsf{tr}=\mathrm{SHAKE256}(\mathsf{pk})$ and $E=\mathrm{Exp}(\mathsf{pk})$. One pass over the constraints computes it from the verifier's run.

*Proof.* The run ends, so ExpandA stops and $\mathsf{pk}$ is a key. Set the glued words as stated. Let $(\tilde c,z,h)$ be the decoding of $\sigma$, and let $\mu$, $c$, $`r=w'_{\mathrm{approx}}`$ and $w_1'$ be the verifier's values.

*The inputs.* Decoding gives $`-2^{19}<z\le 2^{19}`$, so these integers are centered residues, and the norm test says that $\lvert z\rvert\le 2^{19}-121$. Hence $z+2^{19}$ fits in 20 planes. For each coefficient of $r$ and its hint bit, let $v$ be the one integer in $[-q,q)$ that Lemma H gives, with $v\equiv-16r$ and with that bit as its flag. Then $v+2^{23}$ fits in 24 planes, and $v\bmod 16=\mathrm{UseHint}(h,r)=w_1'$. Let $\mathsf{rej}$ mark the bytes that Algorithm 29 rejects, and no others.

*Ranges and weight.* In the constraints of Z, H and W, each carry or flag is defined by one constraint from the inputs and earlier carries, so we compute it. The remaining constraints are the tests. Those of Z and H hold by the bounds just shown, and the flags come out as $h$. A decoded hint has at most 75 ones, by Lemma 4 of hidden standard signatures, so the test of W holds.

*Hashes and sampler.* Computing the permutations in order solves the constraints of K. The first hash is the verifier's $\mu$. The second reads $w_1'$, so it is the verifier's $\tilde c'$, which equals $\tilde c$ because the verifier accepts. The third is then the stream of Algorithm 29. As $\sigma\notin\mathrm{Out}$, Lemma B solves the sampler's constraints, with these marks and with output $c+1$.

*The ring equation.* By Lemma E, the reading of $E$ is $[\mathbf{A}\mid t']$ and $r=\mathbf{A}z+t'c$. So $16(\mathbf{A}z+t'c)+v=0$ by the choice of $v$. Set each committed product of bits to its value. The converse in Lemma R′ then gives the stored sums, quotients and field elements. These words occur in no other constraints. ∎

If SHAKE is a random oracle, a signature falls in Out [with probability](../../code/signing/stock-mldsa-proof/figures.py) $2^{-87.7}$. Appendix E.4 of [the standard-parts design](../systems/standard-parts-design.md) uses both lemmas for its own key digest.

## 3. From the region to the recursion

### Binding the key

Lemma KF needs the right $\mathsf{tr}$ and $E$. So the rest of `ml` hashes them into a *key digest*, and from there into its output $u$:

```math
\mathsf{kd}=H_{\mathrm{ky}}(\mathsf{tr},E),\qquad \mathsf{lw}=H_{\mathrm{kz}}(\mathsf{salt},\mathsf{kd}),\qquad u=H_{1033}(\mathsf{lw},y).
```

The tags ky and kz, and kx in Section 4, are 1091, 1092 and 1090, and are used for nothing else. The key digest takes 783 hash calls, the other two hashes one each, and the proof's header two more. Nothing tests the salt, or that $\mathsf{tr}$ and $E$ come from a key.

The recursive design [assumes an extractor](../../07-recursion.md), which finds the proofs beneath an accepted proof, each with a witness. We call that graph the *derivation*. For `ml` we state the assumption separately, because product constraints are checked by two layers of sumcheck whose intermediate values are never committed.

**Assumption P.** For each proof of `ml` in the derivation, the extractor outputs a witness that meets all its bit, product, hash-call and glue constraints.

The evidence for it is the round-by-round soundness of such proofs, Theorem I in Appendix G of the standard-parts design.

**Lemma ML (opening the output).** Assume P. The extracted witness of a proof of `ml` with output $u$ gives, in linear time, values $(\mathsf{salt},\mathsf{tr},E,y)$ with

```math
u=H_{1033}\big(H_{\mathrm{kz}}(\mathsf{salt},H_{\mathrm{ky}}(\mathsf{tr},E)),y\big),
```

and a solution of Q on the same $\mathsf{tr}$, $y$ and $E$.

*Proof.* The hashes' inputs are wired to the glued words of Q, each read once, in the order hashed. The glue also fixes $\mathsf{cx}$ and the word of all ones. Within the blocks of Q it reads only input, output or unused words. ∎

### A fold with two values

The base keeps the matrices of its circuits with ids below 32 in one public *master table* $M$, which has 54 index bits and now includes `ml`. A recursive step never reads it. Verifying a child leaves the step with *claims* $(w,v)$, each saying that the entries of the table, summed with weights $w$, give $v$. The step *folds* all its claims into one by a sumcheck. The result is its *accumulator*, a point $p$ and the claimed value there of the multilinear extension $\tilde M$. The validator's algorithm, Check, tests the last accumulator outside any circuit, and that test is called the *decider*. Letters are local to this subsection, and the field $F$ has $q_F=2^{192}$ elements.

The region's matrices make a second table $M'$, laid out like $M_2$ in Appendix F.3 of the standard-parts design. It has $n'$ index bits, 47 in form Y and 52 in form X. We read it on 54 bits, as constant in the last $54-n'$, and take all weights to be zero outside their own index ranges. One sumcheck can then serve both tables, and ends at a single point. The accumulator becomes $(p,v,v')$ with $p\in F^{54}$, and the decider tests

```math
v=\tilde M(p)\qquad\text{and}\qquad v'=\tilde M'(p_1,\ldots,p_{n'}).
```

All but four of the base's 16 circuits take this accumulator. Those four cache a note's history, and keep one value. Verifying any child leaves two claims on $M$, and each value of its accumulator is one more. A proof of `ml` has no accumulator, and instead leaves two further claims on $M'$. An accumulator's claims have the weights $\mathrm{eq}(p,\cdot)$ that evaluate a multilinear extension at its point. The other weights are in Section 3 of the proof format for $M$, and in Appendix F.3 for $M'$.

A step with $n$ slots, $1\le n\le 64$, thus holds $N_c\le 4n$ claims $(w_i,v_i)$, numbered from 0 across both tables. It also holds *pads*, which a hiding step adds to its challenges so that the point reveals nothing. Claims and pads are fixed before the first challenge.

- **F0′.** Draw a challenge $\mu'$, and set $`c=\sum_i\mu'^{\,i}v_i`$ over all claims. Set $`w=\sum_i\mu'^{\,i}w_i`$ over the claims on $M$, and $w'$ likewise over those on $M'$.
- **F1′.** Run 54 rounds of sumcheck on $wM+w'M'$, starting from the claimed sum $c$ and updating it in each round. Round $e$ is evaluated at $p_e$, its challenge plus its pad.
- **F2′.** The prover sends $v$ and $v'$. Check that $`\tilde w(p)\,v+\tilde w'(p)\,v'=c`$.

**Lemma (two-value fold).** Fix the claims and pads. After each prefix of the transcript there is a set of *bad* challenges, of density at most $(4n-1)/q_F\le 255/q_F$ at F0′ and $2/q_F$ in each later round. If no challenge is bad, F2′ passes and the decider accepts both values, then all $N_c$ claims are true.

*Proof.* Let $g=\tilde w\tilde M+\tilde w'\tilde M'$, which has degree at most 2 in each variable. Weights vanish outside their ranges, so the sum of $g$ over the Boolean cube is $`\sum_i\mu'^{\,i}u_i`$, where the $u_i$ are the true values of the claims. For $M$ this is as in Theorem 2 of [the proof format](../recursion/self-verifying-proof-format.md). For $M'$, only the points whose last $54-n'$ bits are 0 contribute.

Suppose that some claim is false. Then $`\sum_i\mu'^{\,i}(v_i-u_i)`$ is a nonzero polynomial in $\mu'$ of degree below $N_c$. Call its roots bad; otherwise $c$ is not the sum of $g$. In a round that starts from a false $c$, the prover's polynomial sums to $c$ over $`\{0,1\}`$, so it differs from the true one, and the two agree on at most 2 points. Adding a fixed pad permutes $F$, so at most 2 challenges lead to those points, and we call them bad.

With no bad challenge, the last round leaves $c\ne g(p)$. But the extension of $M'$, read on 54 bits, is $`\tilde M'(p_1,\ldots,p_{n'})`$. So true values $v$ and $v'$ make the left side of F2′ equal to $g(p)$, and F2′ fails. ∎

Lemma 2V in Appendix B of [the hash-node design](../systems/hash-node-design.md) treats the same fold.

**Both values matter to everyone.** F2′ is one equation in two unknowns. When both coefficients are nonzero, a cheating prover chooses which value to falsify, so a false claim about $M$ can move entirely into $v'$. A parent must therefore fold both values, and Check must test both, even for a proof that has nothing to do with signatures. Supply integrity, the guarantee that no value is created, does not depend on what the region's constraints say. But it does depend on evaluating their table, unless [the fold is split](../systems/recursive-lattice-authority.md).

### Down through the recursion

To use the fold, we need the circuits to run it. The base assumes as much in Hypothesis (F), in Section 7 of the proof format, whose conditions (B1) to (B4) we extend. A proof's *header* is the hash under $`H_{\mathrm{agg}}`$ of its id, its rank, its output, its accumulator and the *registry key*, a digest of all the circuits.

**Assumption FR (the recursive circuits are correct).** It has two clauses.

(F′) A witness that satisfies a circuit of ST other than `ml` holds, at places fixed by the id, words that meet these conditions on the real hash.

- (B1) The statement holds the header, whose accumulator now includes $v'$ where there is one.
- (B2) Each child has an id that its slot allows, as in Section 1, and a rank bounded as in the base. Its verifier accepts it, apart from the claims, under the registry key of (B1) and on a statement that holds the child's header. A slot that lists `ml` runs the verifier for `ml`.
- (B3) If there are slots, the fold of their claims ends in the accumulator. It is F0′ to F2′ wherever the accumulator has two values. Every value, everything that defines a weight and, in a hiding step, the commitment to the pads are hashed before $\mu'$.
- (B4) The circuit's [relation](../recursion/self-verifying-proof-relations.md) holds as in the base, except that `null`, `sgx` and `rl` read $\mathsf{lw}$ in place of the key. Each of their signature tests, used or not, is replaced by the equality of $`H_{1033}(\mathsf{lw},y)`$ with the output of its `ml` child.

A witness that meets the hash-call and glue constraints of `ml` meets (B1) with a header that has the output $u$ and no accumulator, and (B2) hashes the header of such a child in the same form.

(Ev) The registry key also hashes $M'$, and Check's evaluator returns $\tilde M$ and $\tilde M'$ for the tables so hashed.

**Corollary (descent in ST).** Assume FR. Take a proof of a circuit other than `ml` whose accumulator the decider accepts, and a witness $W$ that satisfies the circuit at the proof's statement. Then either two headers collide, or $W$ holds the proof's registry key, output and accumulator. In the second case, suppose also that no challenge of the fold in $W$ is bad for its claims and pads. Then every child is accepted by its verifier with true claims, and the decider accepts the child's accumulator, if it has one.

*Proof.* (B1) gives the first part. By (B3) and the lemma, all claims are true. For an accumulator with one value, use Theorem 2 of the proof format, whose proof holds for any fixed table. A true claim with weights $\mathrm{eq}(p,\cdot)$ is exactly the decider's test, and (B2) gives acceptance. ∎

Now follow a path of satisfying witnesses upward, each for a proof in a slot of the next. Barring collisions and bad challenges, a false claim below the root leaves a false value in every accumulator above it, and by (Ev) Check refuses the root.

FR supplies neither the witnesses nor the good challenges. The witnesses come from the extraction assumption in Section 7 of the proof format, read for ST. That none of their folds meets a bad challenge on the real hash is condition (G2) there. The base's (B4) also has a *simulation trapdoor*, the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): a hiding step may output anything if it knows a hash preimage of a public constant. Nobody generates a secret for it, but whoever found a preimage could forge proofs.

We can now say what a signature check establishes. Let $\mathsf{sg}(\mathsf{lw},y)$ mean that the extracted witness of some proof of `ml` in the derivation opens $`H_{1033}(\mathsf{lw},y)`$ to this $\mathsf{lw}$ and $y$, as in Lemma ML. It would not do to say that such a witness exists, since every message has a signature.

**Lemma S (signature checks).** Assume FR, P and extraction for ST. Take a derivation that meets (G2), in which no two headers or extracted openings collide, and no witness holds a preimage of the trapdoor's constant. Then its proofs of `null`, `sgx` and `rl` meet their relations, with $\mathsf{lw}$ in place of the key and $\mathsf{sg}$ as the signature test.

*Proof.* A signature check's slot lists only `ml`, so that id is a constant in the child's header and statement, and the registry key is ST's. The child's four claims are hashed with everything that defines them and folded, so by descent they are true. The check ties the output in the child's header to $`H_{1033}(\mathsf{lw},y)`$, unconditionally. Lemma ML opens the same output, and without a collision the two openings agree. The rest of the relation is (B4). ∎

A proof of `ml` can appear nowhere else, since no other slot lists it and Check refuses it at the root. Assumption SG, in Section 3 of [the main page](stock-mldsa-proof.md), carries any such predicate on to the ledger.

A check that counts toward the threshold is *active*. An idle one still needs a valid child, and takes a filler proof that is the same for everyone, with salt, key seed, message and signing randomness all zero. The filler's secret key is public, so a seat that held the filler's leaf word would be anyone's.

A proof of `ml` shows the key and the signature, so it must stay with the host. What hides them is the step that verifies it, for which we assume that the base's hiding carries over (Theorem (d) of the main page). None of this hides them from someone who can watch the host. Our provers leave them in memory unwiped, and are not constant-time.

## 4. Form X: expanding the matrix in the circuit

Form X computes $E$ instead of hashing it. Its region X contains Q word for word, but $E$ is no longer glued, and the key digest is the single hash call $`\mathsf{kd}=H_{\mathrm{kx}}(\mathsf{tr})`$. The prover supplies the public key itself, as $\rho$ in 4 words and $t_1$ in 10 planes. New constraints hash it to $\mathsf{tr}$, sample $\mathbf{A}$, transform $t'$, and compare the results with $E$. The registry, the slots and the fold are as in form Y.

The two hashing steps follow from Lemma K.

**Lemma T (the key's hash).** Let $`\mathsf{pk}=\rho\,\Vert\,\mathrm{SimpleBitPack}(t_1)`$, in which bit $p$ of a packed polynomial is plane $p\bmod 10$ of coefficient $\lfloor p/10\rfloor$. Twenty permutations force $\mathsf{tr}=\mathrm{SHAKE256}(\mathsf{pk})$. Every string of 2,592 bytes arises from exactly one pair $(\rho,t_1)$.

**Lemma A (candidates).** For each $`i<8`$ and $`j<7`$, five permutations give the first 840 bytes of $`\mathrm{SHAKE128}(\rho\,\Vert\,j\,\Vert\,i)`$. These hold 280 *candidates*, of which number $c$ is bits $24c$ to $24c+22$, as in the standard's CoeffFromThreeBytes.

### Rejection sampling without branches

The standard's RejNTTPoly rejects candidates that are at least $q$, and keeps the first 256 of the others. So an accepted candidate $c$ must move down by $d(c)$, the number of rejections below it. A circuit cannot branch on that distance, but it can move everything at once, one binary digit of the distance at a time. Stage 0 moves a candidate by 1 if bit 0 of $d(c)$ is set, stage 1 moves it by 2 if bit 1 is set, and so on. Here are eight candidates, three of them rejected:

| Position | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|-|-|-|-|-|-|-|-|-|
| Accepted values | $a_0$ | | | $a_3$ | $a_4$ | | $a_6$ | $a_7$ |
| Distance to move | 0 | | | 2 | 2 | | 3 | 3 |
| After stage 0 | $a_0$ | | | $a_3$ | $a_4$ | $a_6$ | $a_7$ | |
| After stage 1 | $a_0$ | $a_3$ | $a_4$ | $a_6$ | $a_7$ | | | |

The bits of $d(c)$ need no adder. Bit 0 is the parity of the rejections below $c$. Keep only every second rejection, and the parity of those is bit 1. This is the *compress* algorithm in Warren's *Hacker's Delight*, run on all 23 planes together.

In full, each position $`c<280`$ has a value $a(c)$, at first its candidate. The mark $`\mathsf{mk}_0(c)`$ is set if bits 13 to 22 of the candidate are all 1 and bits 0 to 12 are not all 0, which says that it is at least $q$. The bit $m(c)$ says that the position is occupied, and starts as the complement of the mark. Stage $k=0,\ldots,4$ computes

```math
\begin{aligned} p_k(c)&=\textstyle\bigoplus_{b<c}\mathsf{mk}_k(b), & \mathsf{mk}_{k+1}(c)&=\mathsf{mk}_k(c)\,p_k(c),\\ \mathsf{mv}(c)&=p_k(c)\,m(c), & \mathsf{sel}(c)&=\mathsf{mv}(c+2^k), \end{aligned}
```

with $\mathsf{mv}$ zero beyond the last position. So $\mathsf{mv}$ marks departures and $\mathsf{sel}$ arrivals. The stage XORs both into $m$, and replaces $a(c)$ by $a(c+2^k)$ wherever $\mathsf{sel}(c)$ is set. Every word is defined from the stream by one constraint. The only test comes at the end, and asks that $m(c)=1$ for all $`c<256`$.

**Lemma J (RejNTTPoly).** These constraints have a solution if and only if at least 256 of the 280 candidates are accepted. In that case the final $a(0),\ldots,a(255)$ are the output of RejNTTPoly.

*Proof.* Number the rejections from 1. By induction, $`\mathsf{mk}_k`$ marks those whose number is divisible by $2^k$, so $p_k(c)$ is bit $k$ of $d(c)$.

We show that after $k$ stages an accepted candidate $c$ sits at $c'=c-(d(c)\bmod 2^k)$, which is never negative. The next stage reads bit $k$ of $d(c')$, where we want that of $d(c)$. But $d(c)-(c-c')\le d(c')\le d(c)$, and the lower bound is $d(c)$ with its low $k$ bits cleared. So the two agree from bit $k$ up, and the candidate moves just when it should.

No two candidates meet or change order. For accepted $`b<c`$, position $b$ is not a rejection, so

```math
c-b>d(c)-d(b)\ge(d(c)\bmod 2^k)-(d(b)\bmod 2^k).
```

Hence $m$ marks exactly the occupied positions, and each holds its candidate's value.

If positions 0 to 255 are all occupied at the end, then, with the order kept and no candidate lost, they hold the first 256 accepted. Conversely, if 256 of the 280 are accepted, then each has $`d(c)\le 24<32`$, and five stages take it to $c-d(c)$. ∎

### Comparing with $E$

Coefficient $4l+u$ ends at bit $l$ of word $u$ of its plane, which is the order that $E$ uses. For an entry $x$ of $E$ in column $j$, put $s=x\oplus N_j$, so that the entry reads as $s-N_j$. We must check that $s\equiv a+N_j\pmod q$, where $`a<q`$ is the sampled coefficient.

One addition does it, if the prover supplies a bit $k$ that says whether to subtract $q$. Let $N'=N_j\bmod q$, and let $C$ be the 23-bit constant $N'$ if $k=0$, or $N'-q+2^{23}$ if $k=1$. Each bit of $C$ is linear in $k$. For $`b<23`$ put $`\mathsf{cy}_b=s_b\oplus a_b\oplus C_b`$, and put $`\mathsf{cy}_{23}=k`$. The constraints are

```math
\mathsf{cy}_0=0,\qquad (s_b\oplus C_b)(s_b\oplus a_b)=\mathsf{cy}_b\oplus\mathsf{cy}_{b+1}\quad(b<23).
```

**Lemma D (the columns of $\mathbf{A}$).** These constraints imply $s-N_j\equiv a\pmod q$. They hold for $s=(a+N_j)\bmod q$ and $`k=[\,a+N'\ge q\,]`$.

*Proof.* The two factors are $`a_b\oplus\mathsf{cy}_b`$ and $`C_b\oplus\mathsf{cy}_b`$, so the constraint makes $`\mathsf{cy}_{b+1}`$ the majority of $a_b$, $C_b$ and $`\mathsf{cy}_b`$. These are the carries of an addition, and the constraints say exactly that $a+C=s+2^{23}k$. That is $s=a+N'$ if $k=0$, and $s=a+N'-q$ if $k=1$. ∎

The last column needs an NTT, which the product constraints already know how to do.

**Lemma R (the column $t'$).** For any bits in the witness, the constraints on the last column imply $s\equiv\mathrm{NTT}(-2^{13}t_1)+N_7\pmod q$, entry by entry, in the order of $E$.

*Proof.* The NTT has four stages, each of two levels of butterflies, and each writes an output as a sum of at most 40 lookups in public tables. An entry is a digit of an input times its weight, reduced modulo $q$, so a sum is below $40q$. The first stage folds the factor $-2^{13}$ into its tables. The first three equate each sum with a stored integer that has planes enough for the largest sum. The fourth adds $N_7$, before reducing, at the input whose butterfly weight is 1. It equates its sum with $s+qk'$, where $k'$ has 6 bits and $s$ is looked up from the digits of the entry $x$. One constraint over $`\mathbb{F}_{2^{192}}`$ packs four such equations. Both sides of each are below $2^{31}$, so by Lemma G they are equal as integers. ∎

**Lemma KX (a witness gives a key and a signature).** A solution of X gives a key $\mathsf{pk}$ with $\mathsf{tr}=\mathrm{SHAKE256}(\mathsf{pk})$, and a string $\sigma$ that $\mathrm{Verify}(\mathsf{pk},y,\sigma,\mathsf{ctx})$ accepts.

*Proof.* Lemma T gives $\mathsf{pk}$, which decodes to the solution's $(\rho,t_1)$. By Lemmas A and J, ExpandA stops on $\rho$, so $\mathsf{pk}$ is a key, and the sampled coefficients are those of $\mathrm{ExpandA}(\rho)$. By Lemmas D and R, the words $E$ read as $[\mathrm{ExpandA}(\rho)\mid\mathrm{NTT}(-2^{13}t_1)]$ modulo $q$, which is the reading of $\mathrm{Exp}(\mathsf{pk})$. Some residues have two encodings, so $E$ need not equal $\mathrm{Exp}(\mathsf{pk})$, but Lemma KF asks only for its reading. ∎

Completeness now has a second exception, besides Out. Call a key *long* if one of its 56 polynomials needs a sixth block of SHAKE128. By Lemmas A and J, no solution of X holds a long key.

**Lemma KXC (a signature gives a witness in form X).** Under the hypotheses of Lemma KC, if $\mathsf{pk}$ is not long, then X has a solution with this $y$ and $\mathsf{tr}=\mathrm{SHAKE256}(\mathsf{pk})$.

*Proof.* Take the solution of Q from Lemma KC, with $E=\mathrm{Exp}(\mathsf{pk})$, and let $(\rho,t_1)$ be the decoding of $\mathsf{pk}$. Computing the permutations solves the constraints of T and A, and T ends in $\mathsf{tr}$. As the key is not long, each stream has at least 256 accepted candidates among its 280, so Lemma J applies and gives the entries of $\mathrm{ExpandA}(\rho)$. An entry of $\mathrm{Exp}(\mathsf{pk})$ has $s=(a+N_j)\bmod q$, which is the case that Lemma D solves. In the last column, set the outputs of the first three stages to their sums, which fit their planes. Each sum of the fourth stage is below $40q$ and is congruent to $\mathrm{NTT}(t')+N_7$. So its remainder modulo $q$ is the $s$ of $\mathrm{Exp}(\mathsf{pk})$, and its quotient fits in $k'$. ∎

A key is long [with probability](../../code/signing/stock-mldsa-proof/figures.py) $2^{-126.6}$ for uniform streams, and the standard's key generation does not test for it.

### What it costs

These are [the counts](../../code/signing/stock-signer-row-lemmas/counts.out) of our circuit.

| | Form Y | Form X |
|-|--:|--:|
| Keccak-f permutations | 11 | 311 |
| Bit constraints, on 64 bits each | 17,828 | 247,752 |
| Product constraints, in groups of 64 | 280 | 312 |
| Blocks for the region | 215 | 1,310 |
| Blocks for hash calls | 787 | 5 |
| Blocks in all | 1,002 | 1,315 |

Hashing the matrix was most of form Y's witness, so expanding it adds only about a third to the blocks. The region has 14 times as many bit constraints, though, and every validator evaluates their table. Of the 229,924 new ones, Keccak takes 78%, rejection sampling 17%, and the comparisons with $E$ the rest. In both forms a mergeable proof has 80,888 bytes and the final proof on chain 59,864. Each is the size in Section 2 of [the proof format](../recursion/self-verifying-proof-format.md), plus the 24 bytes of $v'$.

## 5. Why an unchecked matrix is safe

Return to form Y, which never tests that $E$ is the expansion of a key. Some strings $E$ are no key at all. If $E=0$, then $z=v=0$ satisfies the ring equation for every message. What keeps such a string away from an honest user is that their device has already hashed the right one into the account.

An account has $n$ seats, of which any $t$ can spend, and its key $\mathsf{avk}$ is a hash of $t$, the root of its tree and some further fields. The signature checks keep a count of missing approvals, which starts at $t$, and a mask of the seats already used.

Call a seat *honest* if it belongs to an uncorrupted device that follows the protocol, and that enrolled as follows. It made its leaf from its own seed, found that leaf in the list of members [68], and tested that the leaf words are distinct [66]. All members then compared $\mathsf{avk}$, $t$ and $n$. Honest seats therefore have distinct seeds. The other seats are *malicious*.

Let Col be the event that the hash calls of the extracted witnesses and of the devices contain a collision, a preimage of 0 or a preimage of the trapdoor's constant.

**Lemma M (each counted seat is malicious or has a signature).** Take a derivation under the hypotheses of Lemma S, and an account $\mathsf{avk}$ with at least one honest seat. Suppose that Col does not occur, and that signature checks in the derivation bring the count of missing approvals for $(\mathsf{msg},\mathsf{avk})$ to 0. Then those checks name $t$ distinct seats of the account, and for each honest one the witnesses give a string $\sigma$ that $\mathrm{Verify}(\mathsf{pk},\mathsf{msg},\sigma,\mathsf{ctx})$ accepts, where $\mathsf{pk}$ is that seat's key.

*Proof.* Each active check opens $\mathsf{avk}$ to a threshold and a root. An honest device computed $\mathsf{avk}$ too, so these are the enrolled ones. Each active check lowers the count by one, at a seat that is not yet in the mask. A check may continue a count that it opens from its child's output, where merges and cuts may have carried it. The proof of the Claim in Section 3 of [the relations](../recursion/self-verifying-proof-relations.md) traces such a count, which hashes $\mathsf{msg}$ and $\mathsf{avk}$, back through earlier checks on the same two words to $t$ and an empty mask. That proof applies here. By extraction the derivation is finite and acyclic, and by FR each proof but those of `ml` meets (B4). The argument reads only the witnesses' hash calls, where Col covers the collisions and preimages that the Claim excludes. It uses signatures only as a test, so $\mathsf{sg}$ can be that test.

So $t$ distinct seats have a path from a leaf to the root. None of them is empty, since an empty seat's leaf is 0. By Lemmas S and ML, each has a solution of Q with $y=\mathsf{msg}$, whose $\mathsf{tr}$ and $E$ hash to the leaf word on that path.

At an honest seat, the device has also computed every hash on the path, and $\mathsf{lw}$ and $\mathsf{kd}$, on inputs of the same fixed lengths. With no collision, the witness holds the device's $\mathsf{tr}$ and $E=\mathrm{Exp}(\mathsf{pk})$, and Lemma KF gives the signature. A malicious seat is counted once, whatever it holds. ∎

The lemma ends in signatures. One key serves every account that its device enrolls under the same label, so it takes the device's check of the payment, [dCell], to make a signature an approval for this account. The main page takes that step.

**Lemma M holds in form X too,** if Col includes a second key with an honest device's $\mathsf{tr}$. Lemma ML holds by the same wiring, with $`H_{\mathrm{kx}}(\mathsf{tr})`$ as the key digest and X in place of Q. At an honest seat the openings give the device's $\mathsf{tr}$. Lemma KX gives a key with that hash and a signature under it, and unless Col occurs it is the device's key.

### What a malicious seat can do

A malicious member has three unusual options in form Y.

- **An open seat.** With a matrix such as $E=0$, anyone who has the account's viewing key and the opening of the leaf can sign for the seat.
- **An echo.** The seat accepts an honest member's signatures. The member can copy a $\mathsf{kd}$ seen before the account was founded, under another salt. Or it can keep the honest $\mathsf{tr}$ and enroll an *alias*, another encoding of the same matrix, or a slightly altered matrix. No test of the enrollment records' form prevents this. With two echoes, one honest approval spends from a 3-of-5 account.
- **A dead seat.** With $\mathsf{lw}=0$, nobody can sign.

None of these is a new power. The owner of a well-formed key could publish it, sign whatever another member signs, or erase it. The security game already lets malicious seats approve anything or nothing, and as in the base, a spend needs $t$ honest signatures less the number of malicious seats.

Keys are never added together, and no identifier or assignment of blame reads a signature. So we need no defense against rogue keys, no binding of a signature to its key or message, and no strong unforgeability.

### What the lemma leaves out

The device must compute $\mathsf{lw}$, $\mathsf{kd}$ and $E$ itself. It cannot take them, or a stored matrix, from outside, and in form Y a matching $\mathsf{tr}$ proves nothing about the matrix. The lemma also starts from a sound enrollment, so it does not cover a leaf swapped before the members compare. Founding a shared account rests on duties of its members that nothing enforces. If one is skipped, a malicious member can, for example, replace the only copy of the member list (Appendix I of [the specification](../systems/recursive-design-specification.md)).

Nor does it cover a key kept on a host, a key shared by a threshold signature scheme, the host's one-time key for payments that spend no notes, or a seed read other than as Section 3 of the main page allows.

### The price of not checking

Form Y relies on the device's own code for $\mathsf{kd}$. The device remakes its leaf at each request [72], but a bug or a repeated fault in that code gives the same wrong leaf each time. The seat may then be unable to sign, or be open to anyone who has seen a *reply*, the salt, key and signature that the device sends. Suppose, for example, that the device hashes a last column that reads as zero. The challenge then drops out of the ring equation, so any short $z$ passes, with $v$ the centered residue of $-16\mathbf{A}z$ and no hints. The reply gives the matrix and the salt, which is all that the proof needs. [A test](../../code/signing/stock-signer-row-lemmas/tests/ml.rs) carries this out, along with the open seat and the alias. What the code computes must also never change. Since $\mathsf{avk}$ depends on $\mathsf{lw}$, recovering an account from its seed means reproducing both key generation and $\mathsf{kd}$, bit for bit.

Self-tests can miss a bug that affects only some keys. A complete test needs a second program that recomputes $\mathsf{kd}$ from $\mathsf{pk}$ before the first address is given out. That has a cost in privacy, since the program sees every public key and might match keys to seats. If it is not given the salt, it cannot recognize the leaf word of a key that has sent no reply (Theorem (f) of [the main page](stock-mldsa-proof.md)). That leaves the one hash from $\mathsf{kd}$ to $\mathsf{lw}$ untested.

Form X removes some of this. To recover its leaf, a device needs only standard key generation and the leaf's derivation from the seed, with no encoding of the matrix. Aliases and altered matrices go, since one signature passes under two values of $\mathsf{tr}$ only by a collision of SHAKE256. A malicious seat can still be open to all, or copy a $\mathsf{kd}$.

Even form X cannot vouch for key generation. A bug or a repeated fault there can still disable or open a seat and pass the device's own test, as Section 1 of the main page explains. The lemmas do not cover faults. During signing these can reveal the key of a deterministic lattice signer, as [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) show.
