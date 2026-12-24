# Hidden authorization from a standard signer, before or after proving

In [Tachyon](../../01-tachyon.md), a spend is authorized by a curve signature under a rerandomized key, about 0.1 kB in all. The signature sits beside the proof, and neither reads the other. So a small *device* can hold the seed and approve payments while an untrusted computer, the *host*, makes the proofs, and the two can work [in either order](../../goals.md#r6). How much of this can we keep if the device runs standard ML-DSA?

A published ML-DSA key would link all of its owner's spends, so we publish neither key nor signature. A note commits to its owner's keys, and a zero-knowledge proof says that those keys signed the transaction. The device [makes no proof](../../goals.md#r5) and keeps no counter. It sends the host a key and a signature, 5.3 kB for ML-DSA-65 or 7.2 kB for ML-DSA-87. A [general page on hidden signatures](../signing/hidden-stock-signatures.md) develops this idea for any scheme with a stateless signer. Here we fit it to [the registry design](../systems/registry-specification.md), a hash-based shielded ledger that merges proofs recursively, with circuits from one fixed table, the *registry*.

The catch is that the signature is now part of the witness, so the proof has to wait for it. The *inline* form accepts this: the device signs, and then one proof checks everything. The *detached* form makes two proofs, one about the notes and one about the signatures, and joins them by a salted hash. The *wrapped* form also proves the notes early, but keeps that proof private. When the signatures arrive, a second proof verifies both them and the first proof, and only the second is sent.

The costs below are from [our prototype](../../code/shared/signature-rows), for a payment with two inputs and two outputs. Every form checks two standard ML-DSA-87 signatures. That way [shared accounts](../../goals.md#r12) look like any other account. We count *hash calls*, each a single BLAKE3 compression inside a circuit, and *blocks*, the circuit space that one hash call occupies. [The counts](../../code/shared/signature-rows/sizes.out) are exact. [The sizes and times](../../code/shared/signature-rows/times.out) are medians measured on one core of a Xeon Platinum 8488C.

| Form | Circuit left to prove after signing | Time to prove it | Proofs sent | Hash calls to verify them recursively |
|-|-|-|-|-|
| Inline | 2,424 blocks | 0.8 s | 89 kB | 1,537 |
| Detached | 1,936 blocks | 0.5 s | 66 kB and 90 kB | 1,130 and 1,545 |
| Wrapped | 3,146 blocks | 1.2 s | 91 kB | 1,519 |

Without any signature check, the same payment needs 66 kB. Inline and wrapped proofs rely on longer codes and fewer openings. This slows proving but allows our merge circuits to verify them. With a payment this small, the wrapped form requires more proving after signing than the inline form does. Its advantage is a single proof, which a machine that never sees the notes can complete.

Hashing an expanded key, matrix included, takes 738 blocks, and each circuit hashes two. If every key shared a single matrix, the circuits still to be proved after signing would drop to 1,020, 532 and 1,745 blocks, and the proofs that check signatures would drop to 82, 73 and 90 kB. This deviates from the standard's key generation, and under recursion its unforgeability becomes a separate assumption (Theorem T3). More measurements appear in Section G of the general page.

We prove three things about these forms, taking each call to a device as atomic.

- Given the witnesses behind the proofs, a theft yields a forgery, a hash collision or a preimage of one fixed digest, even if the thief is quantum (Theorem T1). The circuits accept such a preimage as a witness, so that proofs can be simulated.
- With correct circuits, and the random-oracle heuristic at each level, the bound carries through recursion for classical attackers (Theorem T2). It gains an error at each level, and a term for cheating in the checks that recursion defers.
- The signature scheme contributes no term to the bound on what the proofs reveal. Suppose the prover's randomness is fresh, and hidden from the device and from observers. Then a malicious device can signal through its signatures only by refusing or delaying (Theorem U). This result assumes that the circuits accept every valid witness, that their masks satisfy the conditions of Section 2.3, and that the fixed digest has a preimage.

The proofs are on paper. Lean proves the deterministic core of Theorem T1, and the match between the ML-DSA relation and the standard's verifier, in the model of the general page.

## 1. The primitive

### The ledger

We need a little of the registry design, and borrow its symbols. A transaction has *parts*, each with a few inputs and outputs and one *wallet proof*. A part's statement is $x$, and the proof's public input is its digest $`d=H_{\mathrm{stmt}}(x)`$. Time is counted in *epochs*. The statement includes the transaction's $\mathsf{sighash}$, its expiry epoch $`e_{\mathrm{exp}}`$, and the epoch $e$ of its *anchor*, the past state of the ledger that the proof refers to. Square brackets enclose a list of 64-bit words.

A note belongs to a *policy* $\mathsf{pol}$, a small Merkle tree that lists the ways to spend it. Each leaf names a scheme $\mathsf{alg}$, two keys $`\mathsf{ak}_1`$ and $`\mathsf{ak}_2`$ that must both sign, and the epochs $\mathsf{from}$ and $\mathsf{until}$ between which it is *live*. A single signer names one key twice, and a two-of-three account has a leaf for each pair. Keys have two types. A *direct* key signs payments, and a *chain* key certifies a *delegate* to sign in its place for one policy. The delegate is live until an epoch $\mathsf{until}'$ that the certificate states. To approve parts $\mathsf{lo}$ to $\mathsf{hi}$, a device signs $`\mathsf{msg}=H_{\mathrm{msg}}(\mathsf{sighash}\Vert[\mathsf{lo},\mathsf{hi}])`$.

A wallet proof checks the rules in Section 6 of the design. Rules S, O, L and B cover the inputs, the outputs, the fee and the balance. Rule L also commits to $(\mathsf{pol},\mathsf{lo},\mathsf{hi})$ in a value $w_0$, which the $\mathsf{sighash}$ covers. Our subject is **rule A**: some leaf under $\mathsf{pol}$ has $\mathsf{from}\le e$ and $`e_{\mathrm{exp}}<\mathsf{until}`$, and one of two cases holds. Either both keys are direct, and each has signed $\mathsf{msg}$. Or $`\mathsf{ak}_1=\mathsf{ak}_2`$ is a chain key that has certified a delegate for $\mathsf{pol}$ with $`e_{\mathrm{exp}}<\mathsf{until}'`$, and the delegate is a direct key that has signed $\mathsf{msg}$. Each case takes two signature checks.

The circuit also accepts any witness $s$ with $`H_{\mathrm{td}}(s)=0`$. This *simulation trapdoor* is the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), and serves the privacy proofs. Nobody generates a secret, since the target is a public constant, and whoever found a preimage could forge proofs. Assumption TD says that nobody finds one, and TD′ that one exists.

### The signature check

Take a signature scheme $(\mathsf{Gen},\mathsf{Sign},\mathsf{Verify})$ whose signer holds only a seed. The signer must never hash under a *proof tag*, one of the tweaks that the proof system reserves for itself. Let $\mathrm{Exp}$ be any deterministic expansion of public keys, such as the one that turns an ML-DSA seed into a matrix, and let $tr$ be the scheme's hash of the key $pk$. Whoever holds the key computes its *handle*,

```math
\mathsf{ak}=H_{\mathrm{ak}}([\mathsf{alg},\mathsf{type}]\Vert tr\Vert\mathrm{Exp}(pk)).
```

A *signature check* is a relation $\mathrm{Vf}(\mathsf{ak},\mathsf{use},m;\mathsf{wit})$ for a message $m$, where $\mathsf{use}$ is 0 for an approval and 1 for a certificate. It opens $\mathsf{ak}$ and checks $\mathsf{alg}$ and $\mathsf{type}$. Then it recomputes the scheme's message digest $\mu$ from $(tr,\mathsf{use},m)$, and checks a relation $\mathrm{Rv}(\mathrm{Exp}(pk),\mu;\mathsf{wit})$. For every key of the class that $\mathsf{alg}$ names, we ask two things.

- **(KF)** If $\mathrm{Rv}(\mathrm{Exp}(pk),\mu;\mathsf{wit})$ holds, then $\mathsf{wit}$ decodes to a signature on $m$ that $\mathsf{Verify}$ accepts under $pk$.
- **(KC)** Every valid signature outside a public set $\mathrm{Out}$ has a witness.

We ask nothing of $\mathrm{Rv}$ on strings that are not expansions. So keys need no registration and no proof that they are well formed, and the circuit never expands a matrix. A thief may invent a matrix under which signing is easy, but it will not hash to anybody else's handle.

### The three forms

We call whoever proves rule A the *finalizer*, and say that it *finishes* the part. In the **inline form (I)** this is the host, and the signature checks sit inside the wallet proof.

The next two forms split the proof, and join the halves by a salted commitment to the policy:

```math
\mathsf{salt}=\mathrm{PRF}_{\mathsf{th}}([5\vee\mathsf{form}\ll 8,\ \mathsf{alg}]),\qquad\mathsf{rk}=H_{\mathrm{rk}}\big(\mathsf{salt}\Vert H_{\mathrm{au}}([\mathsf{alg},\mathsf{lo},\mathsf{hi}]\Vert\mathsf{pol})\big).
```

Here $\mathsf{th}$ is a secret of the part, and the first input word of the PRF is a tag identifying the form. The host proves rules S, O, L and B. In its proof, a single witness $\mathsf{pol}$ is wired to the spent notes, the outputs, $w_0$ and $\mathsf{rk}$, and a single pair $(\mathsf{lo},\mathsf{hi})$ is wired to $w_0$ and $\mathsf{rk}$. The finalizer opens $\mathsf{rk}$, climbs from a leaf to $\mathsf{pol}$, and proves all of rule A: the dates, $\mathsf{alg}$, the types and the signatures.

The value $\mathsf{rk}$ commits to the policy and not to the keys, so that the leaf is chosen late. Say that Alice and Bob sign for a two-of-three account, and that the same transaction is later finished again with Carol in Bob's place. If $\mathsf{rk}$ hashed $`\mathsf{ak}_1`$ and $`\mathsf{ak}_2`$, as in the option sketched in Section 6 of the design, the host would have to prove again, and the new $\mathsf{rk}$ would show the change of signers.

In the **detached form (D)**, $\mathsf{rk}$ is public, and the finalizer makes an *authorization proof* of the statement

```math
d_a=H_{\mathrm{stmt}}([\mathrm{auth},\mathsf{alg},0],\mathsf{rk},\mathsf{sighash},e_{\mathrm{exp}},e).
```

Validators require both proofs. They compute $d_a$ themselves, from the part and its anchor (the design's rule C3), a step that the prototype omits. Since $d_a$ includes $e$, an anchor in a new epoch needs a new authorization proof, so the wallet must keep the signature or ask for it again.

In the **wrapped form (W)**, the host makes an *inner proof* of the statement $`H_{\mathrm{in}}(d,\mathsf{rk},\mathsf{sighash},e_{\mathrm{exp}},e)`$. The finalizer verifies it inside a zero-knowledge recursive step, the *wrap*, which vouches for the same $d$ as an inline proof would. The value $\mathsf{rk}$ is never public.

In every form, the circuit that checks the signatures also checks $\mathsf{alg}$. If it has room for only one signature, it must check on its own opening of the leaf that $`\mathsf{ak}_1=\mathsf{ak}_2`$, of type direct.

### The games

**Theft.** The attacker controls all hosts, provers and aggregators, and gets every public key. It may call any number of clones of a device, choose their signing randomness $rnd$, corrupt seeds at any time and put arbitrary handles into policies. The game has $N$ keys, and answers at most $2^{64}$ distinct requests $(rnd,m)$ for each. A policy is *honest* if each live leaf holds an uncorrupted key, and each live delegate that such a key certified for it is uncorrupted. The attacker wins if a note of an honest policy is spent under a $\mathsf{sighash}$ and range that its devices did not approve, or under a delegate that they did not certify.

In this game a device call is *atomic*: a request goes in, its screens and confirmation follow, and an answer comes back. A real device is fed a request in fragments by a host that may lie. Rule D0 in Section 8 of the design makes the device read each fragment once and read nothing after approving. The lemma on atomic calls in the design proves that the sessions of a device that follows rules D0 to D6 are calls of this kind, possibly cut short. Its proof treats signing as one key call, a function of the seed and the call's arguments. So it also holds with the signer of Section 2.7 in that place, counting $rnd$ among the arguments. What remains assumed is that the firmware and hardware carry out those rules, that timing gives no secret away, and that a press which the device counts is meant for the page then shown (AT in Section 13 of the design). A device that re-read the request in order to sign it could be made to display one payment and sign a different one, and for such a device the bound on theft does not hold.

**MU.** This is multi-user forgery on a fresh message in the same setting. The attacker chooses $rnd$, calls clones, corrupts other seeds, and has an oracle for the seed's other outputs. Since it chooses $rnd$, plain EUF-CMA security is not enough.

Attackers are classical unless a result says otherwise. In a bound, the name of a game or an assumption stands for the advantage against it. CR is collision resistance: CR1 to CR3 in Section 13 of the design, extended to the hash domains added here.

## 2. Constructions

### 2.1 The key and the signature check

We use the notation of FIPS 204, and a pair such as 9 / 11 gives values for ML-DSA-65 / ML-DSA-87. The device derives

```math
\xi=\mathrm{H2}(\text{seed};\ \text{network},\ \text{branch},\ \text{index},\ \mathsf{type},\ \mathsf{alg},\ \rho_0),
```

with $\mathrm{H2}$ the design's key derivation function, and generates its key from $\xi$ by Algorithm 6 of the standard. Keys come in two classes. **Class F** follows the standard, so each key has its own matrix $A$, which the proof must hide. **Class S** replaces the matrix seed $\rho$ by a public $\rho_0$, so that $A$ is a constant of the circuit. Its key generation is not that of FIPS 204, though signing and verification are. The identifier $\mathsf{alg}$ fixes the parameter set, the class, $\rho_0$ and the layout of the expanded key, across all registries.

Signing is the standard's Algorithm 2, with a context of five fixed bytes followed by $\mathsf{use}$. An approval signs $m=\mathsf{msg}$.

The awkward step for a circuit is to round $r=Az-2^{13}ct_1$ with the help of a hint. Rounding is to multiples of $(q-1)/16$, so multiplying by $-16$ modulo $q$ moves the high part into the low four bits, as [Azouaoui et al.](https://eprint.iacr.org/2022/1406) also observe. Each coefficient of $-16r$ has two representatives $v$ in $[-q,q)$, and the choice between them is exactly the hint.

The check's free inputs are $z$, the vector $v$, and 128 bits that mark the bytes that SampleInBall rejects. From them it derives $w_1=v\bmod 16$, the hint, which is 1 where $\lvert v\rvert>(q-1)/2$, and the challenge $c$. It enforces:

- the ranges $`\lvert z\rvert<\gamma_1-\beta`$ and $`-q\le v<q`$, and a hint of weight at most $\omega$;
- the 9 / 11 Keccak permutations that give $\mu$, $\tilde c$ and the sampler's input;
- SampleInBall, by compacting the unmarked bytes and shuffling with one-hot vectors;
- the ring equation $16(Az-2^{13}ct_1)+v=0$ in $R_q$.

The constraints are exact. Lemmas A1 and A2 of [the sampling page](../recursion/sampling-folding-encoding-lemmas.md) show this for the ranges and the sampler, and Lemma 3 of [the general page](../signing/hidden-stock-signatures.md) shows it for the hints. With $E=-v$, Lemma 5 of that same page yields (KF) and (KC). Its part on this relation, $R$ there, [is proved in Lean](../../lean/signing/hidden-stock-signatures) for the standard's verifier as [note 000014](../../../000014-standards/) states it (`HiddenSigRelation.R_sound` and `R_complete`).

With a public $A$, the rest of the check, without the ring equation and the key's hash, [needs](../../code/signing/product-lane-signature-proof/ring.out) 37 / 46 blocks. For ML-DSA-44, whose high part has 44 values, the hints need different constraints, for example those in S6 of [the supplement to the flat design](../systems/flat-ledger-theorems-details.md).

### 2.2 The bit lane

[Our proof system](../zero-knowledge/hiding-binary-iop.md) works over binary fields and is built for BLAKE3. A *lane* is a further family of constraints that it checks on the same committed witness. The *bit lane* checks any fixed circuit of ANDs, XORs, masks and rotations on committed words, which takes care of Keccak, the ranges and the sampler. In a circuit of $2^{\mathsf{nb}}$ blocks it adds $\mathsf{nb}$ sumcheck rounds, each of 48 bytes and one hash call for a recursive verifier. It also defers one more claim, $v_3$ (Section 2.5).

The new rounds are masked by one-time pads, drawn from a fixed zone of randomness that also masks the opened points of the first codeword. We say that *the pads fit* if they meet the conditions in Section B of [the page on the lanes](../signing/product-lane-signature-proof.md). For $\mathsf{nb}=10$, 11 and 12, this allows at most 55, 51 and 47 opened points. That section also defines the *good* challenges, on which no mask cancels.

**Theorem R (bit lane).** Let the pads fit, let the sizes be within the limits of Corollary 1 there, as ours are, and let the proof's parameters and tags fix the region that the lane occupies. Then each added round has round-by-round knowledge error at most $2L_0/2^{192}$, where $L_0$ is the list size for the first codeword. If the circuit has no product lane, or one with constant slots (Section 2.3), the verifier's view on good challenges is independent of the witness, and with true randomness the proof is witness indistinguishable whatever the hash.

This follows from that corollary and Theorems 1 and 2 there.

### 2.3 The product lane

The ring equation needs integer arithmetic, and a binary field does add integers when it multiplies powers: $g^ag^b=g^{a+b}$. The *product lane* checks an equation among committed bits as an equality between products of powers of a fixed generator $g$, of $`\mathrm{GF}(2^{192})^{*}`$ or $`\mathrm{GF}(2^{64})^{*}`$. [Binius64](https://www.binius.xyz/blueprint/) checks integer multiplication in the exponent too, and [Bloemen et al.](https://eprint.iacr.org/2026/2141) use the idea in BitZ.

The lane handles linear and bilinear equations, with fixed tables, two layers of sumcheck and no second commitment. Each factor of a product has the form $uv+s$, and the lane has *constant slots* if no $s$ depends on the witness, as in the prototype.

**Theorems X1 and X2 (product lane).** If the pads fit, the lane is round-by-round knowledge sound (X1). If it also has constant slots, the view on good challenges is independent of the witness, and each committed symbol is uniform (X2).

These too are Theorems 1 and 2 of the page on the lanes, which treat both lanes together and list the errors. Its Lemma 8 shows that equal powers give equal integers in the ranges used, and its Lemma 9 that the lane expresses the ring equation of Section 2.1.

The privacy results that follow require four conditions on a circuit with lanes, which we cite jointly.

**(Ln)** The pads fit, the sizes are within the limits of Corollary 1 of the page on the lanes, the proof is compiled as that corollary asks, so that the circuit's key hashes the slots' forms and the parameters and tags fix the region that the lanes occupy, and the product lane has constant slots.

When $A$ is hidden, the ring equation [occupies](../../code/signing/product-lane-signature-proof/ring.out) 120 / 178 blocks, compared with 630 / 972 for an adder circuit. For a public $A$ the figures are 84 / 120, versus 336 / 479 for adders that also do the range and hint checks. The trade-off is that a recursive verifier needs [72 to 81 more hash calls](../../code/signing/product-lane-signature-proof/parameters.out) for one signature check.

### 2.4 Using another proof system

A fourth possibility is the *digest form* (H). The wallet proof checks the policy and publishes a salted $\mu$, and a stand-alone proof shows a signature behind that digest, under one key of class S. Unlike $\mathsf{rk}$, the digest depends on the key, so it fixes the signer. Sections E to G of the page on the lanes build that proof, and treat theft and privacy for this form. The theorems below are about the other three.

### 2.5 The wrapped form

[Garg et al.](https://eprint.iacr.org/2025/373) introduce *split provers*, in which one party starts a proof and an assistant finishes it without learning the first witness. They build one from Groth16, and the wrapped form makes a similar split by recursion.

The finalizer gets the inner proof and $`(d,\mathsf{sighash},e_{\mathrm{exp}},e,\mathsf{salt},\mathsf{lo},\mathsf{hi})`$. It is not given $x$, though it can recognize the transaction on chain. It holds the signatures and a policy leaf with its dates and path. Leaves are unsalted, so it can test guesses at the leaves beside its own.

**How recursion works here.** We follow [the tower theorem](../recursion/tower-theorem.md), which analyzes the design's recursion. Words lie in $\mathbb K=\mathrm{GF}(2^{64})$ and challenges in $\mathbb F=\mathrm{GF}(2^{192})$. A hash call $h(k;b)$ takes a *key* $k$ of four words and data $b$ of eight. The registry of circuits has a number $\mathsf{gen}$ and a digest $\mathsf{reg}$.

One step of verifying a proof is too costly for a circuit: evaluating the constraint matrices at a random point. So the verifier $V^{\circ}$ inside a circuit takes the results as *hints*, $v_1$ and $v_2$. The matrices of all circuits form one table $M$, and each hint is a *claim* $(w,y)$, which is true if $\langle M,w\rangle=y$. A sumcheck, the *fold*, reduces any number of claims to one, the *accumulator* $\mathsf{acc}$. It is folded again by the next *merge*, a proof that verifies several others, or checked outside the circuit.

A *stamp* is a proof with its circuit's id, its level in the recursion, its accumulator, and the $\mathsf{root}$ of a hash tree over the digests $d$ that it covers. Wallet proofs have level 0 and no accumulator. The predicate $\mathrm{Acc}$ says that a stamp has an allowed id and level, and verifies with true hints and a true accumulator.

**The inner circuit** $`\mathsf{id}_E`$ has level 0, hiding parameters and no lane. Its witness is $(x',w,\mathsf{alg},\mathsf{salt},s)$, with $x'$ a statement in the inline format. It checks rules S, O, L and B on $(x',w)$, leaving $\mathsf{pol}$ free. It computes $\mathsf{rk}$ from $\mathsf{alg}$, $\mathsf{salt}$ and the $(\mathsf{lo},\mathsf{hi},\mathsf{pol})$ that those rules read in $w$. With every field wired from the witness, it requires $`H_{\mathrm{td}}(s)=0`$ or

```math
\mathsf{root}=H_{\mathrm{in}}\big(H_{\mathrm{stmt}}(x')\Vert\mathsf{rk}\Vert\mathsf{sighash}'\Vert[e'_{\mathrm{exp}},e']\big).
```

Validators refuse a stamp of this circuit (rule C3).

**The wrap** $`\mathsf{id}_W`$ is allowed only at level 1, and has hiding parameters and both lanes. Its constants are $`\mathsf{id}_E`$, $\mathsf{alg}$ and the number of signature checks. Its witness holds $\mathsf{reg}'$, $\mathsf{root}$, $\mathsf{acc}$ and $s$; the inner proof $\pi_E$ with its hints; a witness $W_A$ for rule A; the fold's randomness and messages; and an opening

```math
o=(d',\mathsf{salt},\mathsf{lo},\mathsf{hi},\mathsf{pol},\mathsf{sighash},e_{\mathrm{exp}},e).
```

1. From $o$ it computes $\mathsf{rk}$ and $`X_E=H_{\mathrm{in}}(d'\Vert\mathsf{rk}\Vert\mathsf{sighash}\Vert[e_{\mathrm{exp}},e])`$.
2. It runs $`V^{\circ}(\mathsf{gen},\mathsf{reg}',\mathsf{id}_E,0,X_E,\pi_E,v_1,v_2)`$, even when the trapdoor is used.
3. It checks all of rule A on $o$, with the leaf, path, dates and signatures in $W_A$.
4. It runs the padded fold below, from the key $\mathsf{reg}'$ to $\mathsf{acc}$.
5. It requires $\mathsf{root}=d'$ or $`H_{\mathrm{td}}(s)=0`$.

Its public input is $`X=H_{\mathrm{agg}}([\mathsf{id}_W,1]\Vert\mathsf{reg}'\Vert\mathsf{root}\Vert\mathsf{acc})`$, and its hash tree is a single leaf.

**A reduced table.** The two claims touch only two sets of matrices: those of the hash call, which $M$ keeps under id 0, and those of $`\mathsf{id}_E`$. Because of this, the wrap restricts its fold to them. Its accumulator can then be checked in time independent of the rest of the registry, about [1 ms](../../code/shared/signature-rows/times.out) in the prototype.

Index $M$ by $(u,\mathsf{slot},\mathsf{id})$, with $`\mathsf{slot}<32`$ and $u$ standing for all other variables. Fix a subcube $U_E$, the same for every wrap, by setting some variables of $u$ to 0. For $u\in U_E$ put

```math
M_E(u,\mathsf{slot},0)=\mathbf 1_{\mathsf{slot}<4}\,M(u,\mathsf{slot},0),\qquad M_E(u,\mathsf{slot},1)=M(u,\mathsf{slot},\mathsf{id}_E).
```

The table so defined has $n_v$ variables. In the prototype, $n_v$ equals 38, 39 or 40, depending on whether the largest inner circuit has $2^{10}$, $2^{11}$ or $2^{12}$ blocks. The following condition, asserted at setup, expresses that the table leaves nothing out.

**(E)** For the claims $(w_1,y_1)$ and $(w_2,y_2)$ of $V^{\circ}$ on $`\mathsf{id}_E`$, at all challenges, the pointwise product $Mw_1$ vanishes off $`U_E\times[0,4)\times\{0\}`$, and $Mw_2$ vanishes off $`U_E\times[0,32)\times\{\mathsf{id}_E\}`$.

The *restriction* of $w$ is $w(u,\mathsf{slot},0)$ at $(u,\mathsf{slot},0)$, and $`w(u,\mathsf{slot},\mathsf{id}_E)`$ at $(u,\mathsf{slot},1)$. A wrap's accumulator is $(r,\mathsf{pt},y)$, where $\mathsf{pt}\in\mathbb F^6$ covers the slot and the last bit. It is *true* if the multilinear extension has $\widetilde M_E(r,\mathsf{pt})=y$.

**The padded fold.** The point $(r,\mathsf{pt})$ consists of the fold's challenges, which are ordinarily hashes of the child's transcript. So an ordinary fold would publish a fingerprint of the inner proof. We use the padded messages of Appendix D of [the page on unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md). The finalizer first makes a hiding commitment to its claims and to some one-time pads. The challenges then hash only the commitment, its key and the padded sumcheck messages.

The fold runs on $M_E$ and the restrictions of the two claims. Each call has a fold tweak of its own, which names $`(\mathsf{gen},\mathsf{id}_W)`$.

1. *Randomness.* Draw pads $\dot a_b\in\mathbb F^2$ for $`b<n_v`$, and $t\in\mathbb K^{12}$, $k_0\in\mathbb K^4$ and $s'\in\mathbb K^9$. Let $T'$ be the $4\times 9$ Hankel matrix with $`T'_{ij}=t_{i+j}`$.
2. *The chain $P$.* Let $\mathsf{st}$ be the last digest of the inner transcript. From the key $\mathsf{reg}'$, absorb $`\mathsf{st}\Vert[\mathsf{id}_E]\Vert v_1`$, then $v_2$, then the pads, filling each of the three with zeros to whole calls. The last digest is $a_0$.
3. *Coset calls.* Compute $`c_0=h(a_0+k_0+T's';\ s'_0,\ldots,s'_7)`$ and the commitment $`C=h(c_0;\ s'_8,0,\ldots,0)`$.
4. *Key calls.* From the key $C$, absorb $t_0,\ldots,t_7$, and then $`t_8,\ldots,t_{11}\Vert k_0`$. This last call, $\Psi$, gives the challenge $\nu_0$ that combines the claims.
5. *Rounds.* Round $b$ absorbs its message $(h_0,h_2)$ plus $\dot a_b$, and gives its challenge. The running claim, the final value $`y^{*}`$ and the last check use the unpadded messages, as in layout S of the tower theorem.

In total there are $n_v+\lceil 3n_v/4\rceil+6$ calls: [73 to 76](../../code/keys/stock-signer-authorization). The key calls cannot be dropped, because by itself $C$ binds nothing. If $k_0$ were not absorbed, a cheating finalizer could, once it has seen the challenges, solve for the last pad and then shift $k_0$ to leave $C$ unchanged. [A test](../../code/shared/signature-rows/payment/tests/wrapped_fold.rs) mounts this attack and the analogous one on $t$. Each attack gets a forged inner proof accepted if its words are omitted from the key calls, and fails if they are absorbed.

An *opened padded fold* lists $\mathsf{gen}$, $`\mathsf{id}_W`$, $X_E$, the data of the inner transcript chain under $\mathsf{reg}$, the hints, the randomness, the messages and $`y^{*}`$. The problem $`\mathrm{FOLD}_{\mathrm{pad}}`$ is to find one whose recomputation passes, with $\mathsf{acc}$ true and $v_1$ or $v_2$ false. FOLD is the same problem for the fold in an ordinary merge.

**Levels (a sketch).** The wrap takes the first merge level in Section 7 of the design, so a block proof holds an eighth as many wrapped parts as inline ones. To restore the capacity, one could move the design's levels 1 to 14 up by one and reserve level 1 for $`\mathsf{id}_W`$, which uses all 16 levels. The rules for blocks and relay would then read a level $l$ as $\max(l-1,0)$, and treat a stamp of $`\mathsf{id}_W`$ as a wallet proof.

### 2.6 The prover's randomness

A host's random generator may fail, and a prover that reuses its masks can leak its witness. So every random value in a proof is derived from all of the prover's inputs:

```math
\mathrm{PRF}_k(\text{fresh bits},\ \text{build id},\ \text{transcript key},\ \text{verification key},\ x,\ \text{whole witness},\ \text{attempt number}).
```

The key $k$ combines the part's secret with a second secret that belongs to the prover and is kept for this purpose and no other. The proof parameters and the circuit are part of the verification key. The build id is a digest of the prover and is set at compile time. Equal inputs lead to the same proof, differing inputs lead to randomness that looks independent, and the host stores no state for it. The prototype binds these inputs, but it relies on the fresh bits, since its wallet passes in no secret and its build id is computed at run time.

This rule is why we pay for an early start with a second proof. One would like to commit to most of the witness while waiting for the signature, but masks fixed that early cannot hash the signature.

If the generator is dead, a host free of faults exposes nothing beyond which of its runs had equal inputs. In that case, though, a fault in an unopened Merkle node, or two builds under the same id, leads to two views of one tree. For the stand-alone proof of Section 2.4, an observer holding two such views can test a candidate public key (see Section G of [its page](../signing/product-lane-signature-proof.md)). Whether the other three forms admit such a test is open.

### 2.7 Rules for the device

The device derives each secret under its own tag, uses the hedged signing mode of FIPS 204, and computes $\mu$ itself.

Should a signature fall in $\mathrm{Out}$, the device signs again. $\mathrm{Out}$ consists of ordinary valid signatures that our circuit cannot encode, namely those whose sampler consumes more than the first 136 bytes of SHAKE's output. For a uniform stream this happens with probability [$2^{-140.3}$ / $2^{-87.7}$](../../code/signing/hidden-stock-signatures/parameters.py). A try's $rnd$ is a hash of the request's randomness and the try's index, and the games of Section 1 treat each try as a separate request.

Against faults, such as those of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355), the device computes $\mathsf{ak}$ twice, and replays and verifies each signature before sending it. These are precautions, and the theorems below do not cover faults.

## 3. Theorems on spend authority and hiding

### From theft to forgery

Hedged ML-DSA hashes $rnd$ with a secret $K$ and the digest $\mu$ before using it. So choosing $rnd$ gains the attacker almost nothing, and MU follows from ordinary unforgeability.

**Lemma L1 (standard keys).** Take $N$ keys of class F, with at most $q_i$ signing queries to key $i$. Let $\mathrm{EUF}$ be the EUF-CMA advantage against hedged ML-DSA with the concrete SHAKE, and $\mathrm{prf}(\mathrm{H2})$ the advantage against $\mathrm{H2}$ as a pseudorandom function. Let $\mathrm{prf}'$ be the advantage in telling $(\rho,\rho',\mathrm{SHAKE256}(K\Vert\cdot))$, for uniform $\xi$, from two uniform strings and a random function. Then

```math
\mathrm{MU}\le N\big(\mathrm{EUF}+\mathrm{prf}(\mathrm{H2})+2\,\mathrm{prf}'\big)+\sum_i q_i^2/2^{257}.
```

The lemma is a consequence of Lemma 6 of [the general page](../signing/hidden-stock-signatures.md). Like that lemma, it also holds for quantum attackers that call the devices classically, with the three advantages taken against quantum algorithms that call their oracles classically. With $2^{30}$ keys, the factor $N$ lowers security by 30 bits. In the final term, a key that signs $2^{64}$ times accounts for $2^{-129}$.

**Theorem T1 (theft, given witnesses).** Suppose that the attacker hands over witnesses in place of proofs, without using the trapdoor. In all three forms,

```math
\mathrm{Theft}\le\mathrm{MU}+\mathrm{CR}.
```

The reduction runs the attacker once, as a black box, so the bound also holds for quantum attackers.

[Lean proves](../../lean/signing/hidden-stock-signatures) the step from witnesses to an approval, a forgery or a collision for all three forms (`HiddenSigRelation.theft`). Its ledger is the simpler one of the general page, in which a note, an identifier and $w_0$ are single hashes. The game and the reduction are on paper.

*Proof.* Throughout, "equal" means equal unless the two evaluations give a collision.

*Inline.* The witness opens the note, so it has the note's policy, and its path leads to a leaf that the devices computed. The ledger accepts the part only in an epoch $`e^{*}`$ with $`e\le e^{*}\le e_{\mathrm{exp}}`$, so rule A gives $`\mathsf{from}\le e^{*}<\mathsf{until}`$. The leaf is therefore live, and holds the handle $\mathsf{ak}$ of an honest key. Some signature check opens that handle. With two direct keys, each has its own check. With a chain key, or a circuit that has only one check, this is because $`\mathsf{ak}_1=\mathsf{ak}_2`$.

The witness and the device hold two preimages of $\mathsf{ak}$, so these are equal. Then $tr$, $\mathrm{Exp}(pk)$ and the type are the honest ones, $\mu$ is the digest that $\mathsf{Verify}$ computes, and (KF) gives a signature that $\mathsf{Verify}$ accepts. For a direct key, either this is a forgery or a device signed $\mathsf{msg}$. In the second case, $\mathsf{msg}$ binds $(\mathsf{sighash},\mathsf{lo},\mathsf{hi})$, and the $\mathsf{sighash}$ binds each part's $(\mathsf{pol},\mathsf{lo},\mathsf{hi})$ through $w_0$. The relation puts this part in the range, and a device opens every part of a range that it approves (rules D1 to D4 of the design). So the part was approved. For a chain key, the same step with use 1 shows that it certified the delegate for this policy. Rule A makes the delegate live, so its key is honest, and we repeat the step for that key.

*Detached and wrapped.* The two witnesses have equal $\mathsf{rk}$, $\mathsf{sighash}$, $`e_{\mathrm{exp}}`$ and $e$. In the detached form, validators put these into both statements. In the wrapped form, both witnesses open one output of $`H_{\mathrm{in}}`$, which also fixes $d$. Both open $\mathsf{rk}$, so they agree on $(\mathsf{alg},\mathsf{lo},\mathsf{hi},\mathsf{pol})$. Together they make an inline witness. ∎

A real attacker hands over a stamp, which may sit many levels above the wallet proof. A circuit that computes its own challenge hash leaves the random-oracle model, so [recursive designs assume extraction](../../07-recursion.md). In [the tower theorem](../recursion/tower-theorem.md) the assumption is $`\mathrm{IH}_l`$: an attack on the real hash has a counterpart, no slower and at most $\delta_l$ less successful, when the hash calls of level $l$ go to a random oracle. Extracting at that level then fails with probability at most $\kappa(Q)=Q\varepsilon+Q^2/2^{257}$, for $Q$ queries and round error $\varepsilon=2^{-132}$. The theorem also assumes FC, that the circuits correctly express their relations and that their proof parameters meet $\varepsilon$.

The tower theorem is stated for proofs without lanes, and three adjustments bring lanes in. FC now also demands that the round errors of Theorems R and X1 be at most $\varepsilon$, which Corollary 1 of the page on the lanes secures under (Ln). A stamp passes only with all of its hints true, namely $v_1$, $v_2$ and the hint of each lane. A merge, moreover, absorbs lane hints alongside $v_2$ and folds their claims in with the rest. After these changes, Lemma X of the tower theorem is valid with the bad challenges and the extractor from Theorems R and X1, part (c) of the embedding lemma below controls the larger fold, and extraction time per item rises by two evaluations of $M$.

**Theorem T2 (theft, through recursion).** Let the thief open the stolen note, so that it can test its own win (event V3(a) of the tower theorem). Assume FC, with these changes, and $`\mathrm{IH}_0,\ldots,\mathrm{IH}_L`$, with the limits of $N$ keys and $2^{64}$ requests per key in force at every level. For the detached form, read both assumptions for games that require two items for a part, one for $d$ and one for $d_a$. FC then covers the circuits of both kinds, each with its own relation, and with the constants $[\mathrm{auth},\mathsf{alg},0]$ fixing the length of the second statement. For the wrapped form, read them for the games of the transfer theorem below, where the $`\mathrm{IH}_l`$ are new instances. For that form also assume (E) and $L\ge 1$, and let FOLD include $`\mathrm{FOLD}_{\mathrm{pad}}`$. Then in all three forms, with stamps of level at most $L$,

```math
\mathrm{Theft}\le\mathrm{MU}+\mathrm{CR}+\mathrm{TD}+\mathrm{FOLD}+(L+1)\,\kappa(Q)+\sum_l\delta_l.
```

Here $Q$ and the attacker on the right are those of Theorem 0 of the tower theorem. A counterpart may ask for more signatures than the thief did, so MU is taken at the full limits. For class F, Lemma L1 bounds it with every $q_i=2^{64}$, so that its last term is $N\,2^{-129}$, or $2^{-99}$ for $2^{30}$ keys.

*Proof.* Theorem 0 turns the thief into one that hands over witnesses. It applies because the signer calls no proof tag. Its reductions only relay the devices' messages, so they stay within the limits. For the inline form there is nothing to add, and for the wrapped form we use the transfer theorem below.

For the detached form, the game computes both $d$ and $d_a$ from the part and its anchor, as validators do, and the bottom game asks for a witness for each. Lemma R reads both paths off the maps. Above level 0, Lemma A treats a digest as an opaque leaf, so it is unchanged. The event requires one part, so there are $n=2$ items. At level 0, the extracted statement hashes to $d$ or $d_a$, so it is the game's own statement unless we break CR1 or TD. Its first block holds the circuit's constants, which are the part's form, class and shape, or $[\mathrm{auth},\mathsf{alg},0]$. So each witness is for the relation of its own kind, and a proof without signature checks cannot stand for an inline part or for an authorization.

In each form, apply Theorem T1 to the witnesses. ∎

Given the other assumptions, the $`\mathrm{IH}_l`$ together are about as strong as the conclusion (Section 6 of the tower theorem). What the theorem adds is that an attack which treats its top level's hash as a black box reduces to an attack one level down. That step adds no signing queries, since the extractor never rewinds. The theorem is about the layout of tweaks and folds given there and in Section 2.5. The prototype departs from it, since it builds [the shared prover](../../code/shared/blake3-proof) without the feature `tower`, which selects the tower theorem's tweak families, fold and table of levels.

For class S we need MU with a shared matrix, which we write $`\mathrm{MU}_S`$. The idea is that a reduction, handed one standard key, can declare that key's matrix to be everyone's.

**Theorem T3 (shared matrix).** Let $\xi$ be derived with $\rho_0$ as an input, as in Section 2.1.

- (a) If $\rho_0$ is uniform, then $`\mathrm{MU}_S`$ obeys the bound of Lemma L1, in the standard model.
- (b) If $\rho_0$ is a constant, and SHAKE128 and SHAKE256 are independent classical or quantum random oracles, then the single-key game on messages framed as in Section 2 equals the standard game, query for query.

*Proof.* (a) The proof of Lemma 6 on [the general page](../signing/hidden-stock-signatures.md), from which Lemma L1 follows, replaces $(\rho,\rho',\mathrm{SHAKE256}(K\Vert\cdot))$ by its ideal version, and then restores it. In between, a key with a uniform $\rho_0$ is distributed as a standard key. So the forger takes $\rho_0$ from its challenge key, and makes all other keys from it. Part (b) is Lemma 7(b) there. ∎

Theorem T3 does not combine with Theorem T2, where the matrix is a constant of the circuit and provers compute the concrete Keccak. There $`\mathrm{MU}_S`$ for the concrete SHAKE is an assumption, with (b) as evidence. Theorem T3 also bounds only the first theft, and says nothing of the cost of further ones under the same matrix. [Alkim, Ducas, Pöppelmann and Schwabe](https://eprint.iacr.org/2015/1092) call this concern "all for the price of one". Class F has neither drawback.

**Remark T4.** The proof of Theorem T1 speaks only of honest keys. It uses no strong unforgeability, and none of the exclusive ownership, non-resignability and message binding studied by [Cremers et al.](https://eprint.iacr.org/2020/1525) We claim none of these for unchecked expansions.

### Soundness of the wrapped form

To add the wrap to [the tower theorem](../recursion/tower-theorem.md), we need three things. Merges must be able to take in its smaller accumulator, its padded fold must be sound, and the extractor must reunite the two halves of a witness. Lemmas A, D, F0, F, R and X below are those of that page. Lemma F0 counts the *bad* challenges of a fold, which could turn a false claim into a true one, and bounds their density by $e_f$. Lemma F then bounds FOLD in *model (S)*, where one random oracle computes the fold's calls, the transcripts and $`H_{\mathrm{agg}}`$.

**Lemma (embedding).**

- (a) Under (E), a claim of $V^{\circ}$ on $`\mathsf{id}_E`$ is true on $M$ if and only if its restriction is true on $M_E$.
- (b) An accumulator $(r,\mathsf{pt},y)$ is true if and only if $\langle M,w\rangle=y$, for the $w$ below. So checking it reads two matrices, under any registry.
- (c) Lemmas F0 and F hold when a merge of arity $k\le 16$ reads a wrap's accumulator as the claim $(w,y)$. There are at most $5k$ claims, and $e_f\le 79/2^{192}$.

```math
w(u,\mathsf{slot},\mathsf{id})=\mathbf 1_{u\in U_E}\,\mathrm{eq}(r,u)\,\mathrm{eq}(\mathsf{pt}_{0..4},\mathsf{slot})\,\big((1+\mathsf{pt}_5)\,\mathbf 1_{\mathsf{slot}<4}\,\mathbf 1_{\mathsf{id}=0}+\mathsf{pt}_5\,\mathbf 1_{\mathsf{id}=\mathsf{id}_E}\big).
```

*Proof.* (a) The two sums have the same nonzero terms. (b) Expand $\widetilde M_E(r,\mathsf{pt})$ in its last variable, using $`\mathrm{eq}(\mathsf{pt}_5,0)=1+\mathsf{pt}_5`$.

(c) Lemma F0 uses only that the claims are fixed before $\nu_0$. Our $w$ is a sum of two tensor products, fixed by $\mathsf{acc}$, which is in the input of $`H_{\mathrm{agg}}`$, and by the child's id, which is in a fold call. Lemma F needs each call to determine the tweaks of the calls that it reads (clause T1 of Rule T′ there). The last tweak of $`H_{\mathrm{agg}}`$ now depends on the length of $\mathsf{acc}$, but that is a function of the id in the first transcript call. Finally, a child has at most one accumulator and four hints: $v_1$, $v_2$ and one for each lane. The lanes' tables are in $M$, and their claims are fixed just as the first two are. ∎

**Lemma (padded fold).** Assume (E). In model (S), an attacker with $Q$ queries wins FOLD or $`\mathrm{FOLD}_{\mathrm{pad}}`$ with probability at most $Qe_f+Q^2/2^{257}$. For a quantum attacker the bound is $10Q^2(e_f+Q/2^{256})+2v/2^{256}$. Here $v$ is the number of calls that check the fold, and $Q$ counts them as in Lemma F.

Lemma F is proved on the database $D$ of oracle queries. Certain 32-byte *windows* of an input hold the digests of earlier calls, and each window *names* the tweak of its call. Following the windows back gives the input's *reading*, the history that fixes which answers are bad. Lemma D bounds the probability of a collision or a bad answer. It needs each old entry to *forbid* at most one digest for a new entry, where a forbidden digest would cause a collision or change an old reading. The padded fold seems not to fit, since $a_0$ is masked and lies in no window. But the mask is known by the time of $\Psi$, which is the first call to give a challenge.

*Proof.* Keep the windows of Lemma F, and add these for $`\mathsf{id}_W`$.

- The key of each call names the call before it, except in $c_0$ and the first call of $P$.
- Words 0 to 3 of the first call of $P$ name the last tweak of the inner proof's transcript.
- The call $\Psi$ also has a *derived* window. If its key leads in $D$, through the first key call and $C$, to an entry $c_0$ with key $y_c$, then the value $y_c+k_0+T's'$ names the last tweak of $P$.

Rank the calls in the order $`H_{\mathrm{agg}}`$, transcripts, $P$, coset calls, key calls, rounds, with the other folds also above the transcripts.

Lemma D holds with the derived window. Add a new input with tweak $\tau$ to a collision-free $D$. An old entry forbids its own digest, or the content of its window that names $\tau$, or, if it is a $\Psi$ and $\tau$ is the last tweak of $P$, its derived value in $D$. These cases need different $\tau$, so it forbids at most one digest. If the new digest avoids them all, there is no collision and no walk along keys changes. So no old entry's derived value changes or appears, and no old reading changes. The new input's reading visits only lower ranks. The rest of the proof of Lemma D stands.

Call the reading of $\Psi$ or of a round *complete* if all its chains reach their first calls, with the key $\mathsf{reg}$ and the words and padding that the check would use. A complete reading fixes both claims, whose challenges are prefixes of digests in it. It also fixes the pads, hence all the unpadded messages, and the earlier challenges. For such a reading, take the bad set from Lemma F0 on $M_E$ with two claims, which has at most 2 values. For any other, take it empty.

Suppose that $D$ holds the calls of the check, with no collision and no bad answer. Then each reading is the check's own run, since there $y_c+k_0+T's'=a_0$. Lemma F0 and part (a) of the embedding lemma exclude a win. Different ids have disjoint fold tweaks, so one use of Lemma D serves both problems. ∎

The tower theorem peels off one level at a time. In its game $G_l$, the attacker causes an event such as a theft, and shows an *item* $(\mathsf{sg},p)$ for each part involved. This is an accepted stamp of level at most $l$, with a path $p$ that hashes the part's digest up to its root: $\mathsf{root}=\mathrm{up}(p,d)$. In $`G_{-1}`$ it shows a witness for the relation $R$ instead. It may also win by outputting a *break* of CR1, TD or FOLD. Lemma A takes an attacker from $G_l$ to $`G_{l-1}`$.

Extracting from a wrap does not give an item. It gives half of a witness, and an inner proof whose root is not $d$. So we let that pair count as evidence, and change the games as follows.

- $R$ is the inline relation, taken as a union over the schemes $\mathsf{alg}$ in use. Inline circuits may be in use beside wrapped ones, so parts of one size may have several ids, and clause 5 of FC is read as fixing the statement's length and a set of circuits. Both provers are inside the attacker.
- FC also covers $`\mathsf{id}_E`$ and $`\mathsf{id}_W`$, with the round errors of Theorems R and X1 at most $\varepsilon$.
- $\mathrm{Acc}$ asks that all hints be true and, for a wrap, that $\mathsf{acc}$ be true on $M_E$. Merges and the check for FOLD take in all hints, and read a wrap's accumulator as in the embedding lemma. Levels run to 15.
- Breaks include $`\mathrm{FOLD}_{\mathrm{pad}}`$, and CR1 includes the domains in, rk, au and ak.
- Every $G_l$ with $l\ge 0$ also accepts a *split item* $`(\mathsf{id}_W,\mathsf{sg}_E,o,W_A,p)`$. Here $`\mathsf{id}_W`$ is allowed at level 1 in the part's registry. The stamp $`\mathsf{sg}_E`$ is for its $`\mathsf{id}_E`$ under that registry, satisfies $\mathrm{Acc}$ and has root $X_E(o)$. The witness $W_A$ meets rule A on $o$ under the constants of $`\mathsf{id}_W`$, and $d'=\mathrm{up}(p,d)$.

**Theorem (transfer for W).** Let $L\ge 1$. Assume FC, (E), and $`\mathrm{IH}_0,\ldots,\mathrm{IH}_L`$ for these games. Then for each event that the attacker can test,

```math
\mathrm{Adv}(\mathcal A_L)\le\mathrm{Adv}_{G_{-1}}+\mathrm{CR1}+\mathrm{TD}+\mathrm{FOLD}+\mathrm{FOLD}_{\mathrm{pad}}+(L+1)\,\kappa(Q)+\sum_l\delta_l,
```

with the attackers $\mathcal A_l$, their time $`T^{*}`$ and $Q$ as in Theorem 0 of the tower theorem. The time $t_X$ to extract one item now covers up to five evaluations of $M$.

*Proof.* Lemma R turns a real attack into a win in $G_L$. It gives $L=10$ or $14$, or $11$ or $15$ with the levels sketched in Section 2.5. A validator that has seen every part's own stamp has $L=1$, by the argument given there for $L=0$. So it suffices to extend Lemma A. Rule A and the devices call no proof tag, so for $l\ge 1$ the reduction passes split items on unchanged. Lemma X and FC give a witness for each stamp of level $l$.

*A merge* is treated as before, with a wrap's accumulator as one more claim.

*An item $(\mathsf{sg},p)$ of a wrap.* The stamp and the witness give two inputs of $`H_{\mathrm{agg}}`$ with output $X$, so $(\mathsf{reg}',\mathsf{root},\mathsf{acc})$ are those of $\mathsf{sg}$, or we break CR1. If $`H_{\mathrm{td}}(s)=0`$, output $s$. Otherwise $d'=\mathsf{root}=\mathrm{up}(p,d)$. If $v_1$ or $v_2$ is false, the witness holds an opened padded fold that ends in the true accumulator of $\mathsf{sg}$, which breaks $`\mathrm{FOLD}_{\mathrm{pad}}`$. Otherwise $`(\mathsf{gen},\mathsf{id}_E,0,X_E,\pi_E)`$ satisfies $\mathrm{Acc}$ under the real hash, and we output the split item.

*Level 0.* Inline items are treated as before. In the other cases, output $s$ if the witness uses the trapdoor. If not, an ordinary item of $`\mathsf{id}_E`$ breaks CR1. Its root is an output of $`H_{\mathrm{in}}`$, and also equals $\mathrm{up}(p,d)$, an output of the tree's hash or of $`H_{\mathrm{stmt}}`$.

For a split item, extract $(x',w,\mathsf{alg}',\mathsf{salt}')$. Each of the following holds unless we break CR1. The two openings of $X_E$ give $`H_{\mathrm{stmt}}(x')=d'`$, and equal $\mathsf{rk}$, $\mathsf{sighash}$, $`e_{\mathrm{exp}}`$ and $e$. The two openings of $\mathsf{rk}$ and of its $`H_{\mathrm{au}}`$ value give equal $(\mathsf{alg},\mathsf{lo},\mathsf{hi},\mathsf{pol})$. From $`H_{\mathrm{stmt}}(x')=\mathrm{up}(p,d)`$, the path is empty and $x'=x$. The inner circuit computes $\mathsf{rk}$ from the values that its rules read, so rules S, O, L and B hold by $w$, and rule A holds by $W_A$, on the same values. In a wrap with one signature check, it serves as both, since $`\mathsf{ak}_1=\mathsf{ak}_2`$. Hence $(x,(w,W_A))$ is in $R$.

Each part keeps a single item throughout, and the steps chain as in Theorem 0. ∎

Give CR1 to CR3 their generic values, count one term for both folds, and take $\delta_l=0$. Then [we compute](../../code/keys/stock-signer-authorization) that the bound on supply integrity, against creating value, reaches 1/2 at $Q=2^{126.6}$, $2^{125.7}$ and $2^{125.5}$ for $L=1$, 11 and 15. That is only about 0.05 to 0.3 bit below the inline form. The real price is that there is no case $L=0$: even a validator that checks every payment's own proof relies on one step of recursion.

The quantum Lemma A-Q and Theorem 0-Q of the tower theorem carry over under their hypotheses, since they take the same steps with Lemma D(b). With the values for ideal hashes in Section 8 of that page, [we compute](../../code/keys/stock-signer-authorization) that the bound on supply integrity then reaches 1/2 at $Q=2^{63.3}$, $2^{62.0}$ and $2^{61.8}$ for $L=1$, 11 and 15. As there, $Q$ includes the work of honest miners and provers, and of extraction, which limits the number of parts. For theft, MU is taken against the recording attackers of that section. The lattice problems under ML-DSA have no bound in queries alone, and Section B of the general page prices that term. The transfer does not cover an honest prover or finalizer outside the attacker, and so not Theorem G of the tower theorem.

### Privacy

No statement depends on the signature, or on which leaf of the policy signed. Both enter only the witness. So if a proof hides its witness, we can swap that witness for the trapdoor, and the signature scheme drops out of the game.

**Theorem U (the signature adds no privacy term).** In all three forms, under the hypotheses of the last proposition below, the bound on simulating the proofs has no term for the signature scheme, however the signer chooses its signatures. In particular, let the provers use true randomness, or follow Section 2.6 with a key $k$ that neither the device nor the observer knows and fresh bits that do not repeat, or with uniform fresh bits that neither of them sees. Then a malicious device has no channel to the chain through its signatures, beyond refusal and delay.

If the host's generator is dead, the device does have a channel. By repeating its signature or not, it chooses whether a second finish equals the first.

Privacy depends on the proofs being hiding, and, in the detached form or when an inner proof is revealed, on $\mathsf{rk}$ being hiding too. Because a prover can abort and try again, the bounds are stated in terms of *attempts*, and every attempt ends either with a proof or with an abort. An attempt aborts whenever its challenges are not good, and otherwise only on public tests, following Appendix A of [the page on unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md). Such challenges therefore reveal nothing and contribute no term to the bounds. When the first commitment of a proof has $n_0$ Merkle leaves carrying $n_s$ words of salt each, set

```math
\kappa^{*}=n_0\,2^{256-64n_s}+2^{-320}.
```

A single attempt at a level-0 proof with hiding parameters, made on a satisfying assignment with true randomness, is within Kullback–Leibler divergence $`n_0\,2^{256-64n_s}`$ of a distribution over proofs and aborts that is determined by its circuit and root alone. In the absence of lanes, this is Theorem 4 of [the proof system's page](../zero-knowledge/hiding-binary-iop.md). With lanes and under (Ln), it is Theorem C.1 of the page on unlinkable re-proofs applied with a cap of one attempt, and Theorems R and X2 provide the hypotheses of that theorem. The later commitments are functions of values that those theorems allow the verifier to see, so the bound involves only the first. For the wrap we prove the analogous bound, in which the padded fold contributes the extra term $2^{-320}$.

Hiding needs complete circuits. If the wrap failed on certain valid inner proofs, their maker could recognize them by the failure. For wallet proofs we assume *encoder completeness*: every valid witness, and the trapdoor with a dummy witness, gives a satisfying assignment. For the wrap we assume the following, which is condition (C) in Appendix D of the page on unlinkable re-proofs.

**Assumption CW.** Call $(o,W_A,\pi_E,s)$ a *valid input* for $\mathsf{root}$ if $`(\mathsf{gen},\mathsf{id}_E,0,X_E(o),\pi_E)`$ satisfies $\mathrm{Acc}$, $W_A$ meets rule A on $o$, and either $\mathsf{root}=d'$ or $`H_{\mathrm{td}}(s)=0`$. For every valid input and all randomness of the fold, the honest assignment satisfies the circuit. The finalizer refuses other inputs, draws the fold's randomness afresh at each attempt, and aborts only as Appendix A of that page allows.

**Proposition (W hides).** Assume (E), (Ln) and true randomness. The following hold for every hash $h$ for which CW holds.

- (a) There is a distribution $`\mathsf D^{*}(\mathsf{reg},\mathsf{id}_W,\mathsf{root})`$ from which the accumulator and the proof or abort of one attempt have Kullback–Leibler divergence at most $`\kappa^{*}`$. This holds for every valid input, whoever made $\pi_E$.
- (b) Under TD′, $N$ adaptive attempts are within statistical distance $`\sqrt{2N\kappa^{*}}`$ of a simulation from their roots, the trapdoor $s$ and one fixed valid input. The observer may be unbounded or quantum, and may hold all the inputs.
- (c) Under TD′ and encoder completeness for $`\mathsf{id}_E`$, the finalizer's view $(o,W_A,\pi_E)$, for an honest $\pi_E$, is close to one computed from $`(o,W_A,\mathsf{id}_E,s)`$ and one fixed inner witness. The distance is that of Theorem 5 of the proof system's page.

The prototype has $n_s=8$, and its wrap for standard keys has $n_0=35\cdot 2^{15}$. [We compute](../../code/keys/stock-signer-authorization) that the bound in (b) is then $2^{-117.4}$ for one attempt. That figure is for true randomness, and the salts alone take 73 MB of it. The proofs that we timed expand keys instead, which adds the term $\mathrm{coins}$ of the proposition U in full, below.

*Proof.* (a) We use Lemma D.1(d) of the page on unlinkable re-proofs. Its proof needs only three facts. The digest $a_0$ is a function of the input and the pads. The coset calls read $t$ and $k_0$ only through their argument. And the challenges read only $(t,k_0,C)$ and the padded messages. The commitment has 256 bits and its salt $s'$ has 576, so $(r,\mathsf{pt})$ has divergence at most $2^{256-576}$ from a distribution that does not depend on the input.

The claims are true on $M_E$, so $y=\widetilde M_E(r,\mathsf{pt})$, and by CW the assignment is a witness for $X$. With both lanes, the view on good challenges is independent of the witness (Theorems R and X2), and each committed symbol is uniform (Theorem X2). These are the hypotheses (PWI) and (U) of Theorem C.1 of the page on unlinkable re-proofs, for the $n_0$ leaves of the first commitment. With a cap of one attempt, it puts the proof or abort within divergence $`n_0\,2^{256-64n_s}`$ of a distribution that depends only on $`(\mathsf{reg},\mathsf{id}_W,X)`$. The two divergences add by the chain rule, as in its Theorem D.2.

(b) With $s$, the fixed input is valid for every root, so (a) covers the simulation too. Divergences add over adaptive attempts by the chain rule. So the real attempts and the simulated ones are each within $`\sqrt{N\kappa^{*}/2}`$ of $N$ draws from $`\mathsf D^{*}`$, by Pinsker's inequality.

(c) Use the trapdoor branch of $`\mathsf{id}_E`$ on $X_E(o)$. ∎

**Game Unlink.** A *world* is an interactive challenger that runs honest hosts, provers and finalizers. It calls a *signer*, which is any procedure that holds all the secret keys and, on a request, refuses or returns strings after a delay.

Hosts and finalizers prove only valid witnesses. A finalizer treats as a refusal anything but valid signatures outside $\mathrm{Out}$, and likewise a failed check of rule A. It uses the signer's strings only in its witness and in deriving its randomness, and nothing else in the world reads them. The policy leaf, its path and any certificate enter only those two places, the request and the choice of circuit id. Proving time is not shown.

The attacker gets all the public keys at once, all released statements and stamps, and whatever else the world shows, but no witness of a signature check. In the wrapped form it also gets $\pi_E$, which it may supply itself. For two worlds $`\mathrm{Ch}_0`$ and $`\mathrm{Ch}_1`$, its advantage $\mathrm{Adv}$ is the difference between its probabilities of outputting 1.

Let $`\mathrm{Ch}_b^{\circ}`$ be $`\mathrm{Ch}_b`$ with every honest attempt at a wrap or a proof of level 0 computed from its id, its root, the trapdoor $s$, one fixed witness for that id and true randomness. Let $\mathrm{Adv}^{\circ}$ be the advantage between these two simulated worlds.

**Proposition (U in full).** Assume TD′, (KC), encoder completeness and hiding parameters at level 0, and (Ln) for every circuit with lanes. For the wrapped form, also assume CW and (E). Let provers use true randomness, or follow Section 2.6 with $k$ hidden from the attacker and the signer. Take $N$ attempts in all, let $`\kappa^{*}`$ be the largest over the parameters used, and put $`\eta=\sqrt{2N\kappa^{*}}+\mathrm{coins}`$. Then the attacker tells $`\mathrm{Ch}_b`$ from $`\mathrm{Ch}_b^{\circ}`$ with advantage at most $\eta$, so

```math
\mathrm{Adv}\le 2\eta+\mathrm{Adv}^{\circ}.
```

The world $`\mathrm{Ch}_b^{\circ}`$ depends on the signer only through refusals and delays, and on the policy leaf only through those and the circuit id. The term $\mathrm{coins}$ is 0 for true randomness. Otherwise it is the multi-user advantage of the attacker, the signer and the rest of the world together against the derivation of $k$ and $`\mathrm{PRF}_k`$, keyed by the provers' own secrets, plus the probability that the fresh bits repeat. If $k$ is not hidden, as in the prototype, but the fresh bits are uniform, drawn anew for each attempt and hidden from the attacker and the signer, the same bound holds with those bits as the keys.

*Proof.* Make the provers' randomness uniform, at the cost of $\mathrm{coins}$. Let $I_b$ be $`\mathrm{Ch}_b`$ with every such attempt drawn from the distribution for its circuit and root: $`\mathsf D^{*}`$ for a wrap, and the one described above at level 0. In $`\mathrm{Ch}_b`$ each attempt has a valid witness, by (KC) and the game's rules. In $`\mathrm{Ch}_b^{\circ}`$ it has the trapdoor. By encoder completeness or CW, both give satisfying assignments, so each attempt in either world has divergence at most $`\kappa^{*}`$ from its draw in $I_b$, whatever came before. Everything else runs alike in the three worlds. By the chain rule and Pinsker's inequality, each of the two is within $`\sqrt{N\kappa^{*}/2}`$ of $I_b$. Finally, the roots $d$ and $d_a$ read no signature, $\mathsf{rk}$ reads only the salt and $(\mathsf{alg},\mathsf{lo},\mathsf{hi},\mathsf{pol})$, and $\pi_E$ reads neither signature nor leaf. ∎

The proof's first step runs the attacker and the signer once, and the others are statistical. So by [the one-run lift](../../12-quantum-proofs.md#the-one-run-lift) both may be quantum, if their messages are classical and $\mathrm{coins}$ is taken against quantum algorithms. With true randomness they may be unbounded.

The prototype expands two 256-bit keys for each attempt at a wrap. For an ideal keyed hash and $U$ keys, Lemma K5 of [the toolkit for quantum oracles](../quantum-proofs/quantum-oracle-kit.md) bounds $\mathrm{coins}$ by about $4q^2U/2^{256}+U^2/2^{257}$ against $q$ quantum queries. In the wrap for standard keys, this [passes](../../code/keys/stock-signer-authorization/bounds.out) the first term of $\eta$ at about $q=2^{68}$ for one attempt, and $2^{58}$ for $N=2^{40}$.

A stamp's id, level and length are public. So the form, the scheme and the number of signature checks all show, unless all parts of one size use the same circuit.

**On the whole ledger (a sketch).** Let $`\mathrm{Ch}_b`$ be the worlds of Theorem 3, the privacy theorem, in Section 13 of [the design](../systems/registry-specification.md). That theorem's proof begins by replacing witnesses with the trapdoor, and the proposition is this first step. Bounding $\mathrm{Adv}^{\circ}$ requires the rest of its hybrids, the statement HY, which we assume for the form in use and against an attacker that additionally holds every public key. Every $\xi$ is derived from the seed under dedicated tags, which adds an extra $\mathrm{prf}(\mathrm{H2})$ for each seed. When the form is detached or $\pi_E$ is revealed, the PRF assumption of the design has to extend to $`H_{\mathrm{rk}}`$ as well, keyed through its salt. The signature scheme then contributes nothing to the theorem's hybrid term $\delta$. Its terms $`\varepsilon_{\mathrm{int}}`$ and $\varepsilon_g$, which cover unapproved parts, still contain MU, through Theorem T2.
