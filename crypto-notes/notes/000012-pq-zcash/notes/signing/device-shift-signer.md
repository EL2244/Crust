# A device that shifts its own lattice key

In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, each spend is signed under a freshly rerandomized key, which hides its owner. A lattice key $t=As_1+s_2$ can be rerandomized too. Pick a short *shift* $r$ and round $t+Ar$ to a *shifted key* $t_1$. To move a signature with challenge $c$ and response $z$ to the new key, replace $z$ by $z'=z+cr$.

In [our scheme for the standard ML-DSA verifier](../keys/stock-verifier-key-shift.md), this is the job of the *host*, the untrusted computer that drives the signing *device*. Here the device does it. It can then hash the message and a digest of its firmware into $r$, which is how our one-message scheme for [signing and proving in either order](../keys/either-order-signing.md) keeps a shifted key from signing twice.

Signing only once matters, because each signature says a little about $r$. Suppose that $z$ is uniform from 0 to 99, and $r$ from 0 to 9. Seeing $z+r=50$ reveals nothing, but seeing 105 reveals that $r\ge 6$. Our $r$ has 2,821 more bits than $t_1$, and our proof charges 2,365 of them for a signature, so it has room for just one. If the shifted signature fails its final tests, the device therefore does not retry. It refuses openly, and the host starts afresh. [Nilas](../../../000001-threshold-ml-dsa/ideas/test-skipped/nilas.md), a threshold signer of note 000001, also retires a key before its signatures have leaked too much, by counting them against [a budget](../../../000001-threshold-ml-dsa/ideas/walls/leaks-and-counts.md). Here the budget is a single signature. It needs no counter if the host sends one request for each shifted key, or if signing is deterministic and free of faults, and $r$ depends on the message and the firmware, as in the one-message scheme.

The scheme needs a verifier of its own, whose limits we can set so that refusals are rare: we estimate $2^{-40}$, against about 1% under ML-DSA-87's limit of 75 hint bits. Key and signature take 7,232 bytes, against 7,187 for ML-DSA-87 without the seed of its matrix, and forgery reduces to the same lattice problems. With true randomness and $r$ unseen, the outputs under any two of $2^{100}$ keys are within statistical distance $2^{-146.7}$, on average over $A$ and the keys. If the randomness is seeded from a secret request, an observer with $2^{128}$ quantum queries gains at most a further $2^{-123.4}$ from one signature.

## 1. One shift and no retry

Notation, numbered results, conditions and lettered sections are those of [the scheme for the standard verifier](../keys/stock-verifier-key-shift.md), at the parameters of ML-DSA-87. All keys share the matrix $A$ and omit its 32-byte seed. A challenge has $\tau=60$ coefficients $\pm1$, and $|\cdot|$ is the largest absolute value of a centered coefficient.

**Signer D.** The host draws a fresh 64-byte string $\theta$, which seeds a sequence of candidates for $r$, called *tries*. Knowing $t$, it finds the first try that puts every coefficient of $t_1$ in $[1,1022]$. Its request carries the message, $\theta$ and the number of that try. Once the user approves, the device does the following.

1. From $\theta$, the try's number and perhaps other values that the host knows, derive a 64-byte salt for the masks and a shift $r$ with coefficients uniform on $[-B,B-1]$, where $B=4096$. Write $t+Ar=2^{13}t_1+e$, with $e$ in $[-4095,4096]$.
2. Hash $t_1$ and the message to $\mu$. Run *trials* on $\mu$ until one yields $(c,z)$. A trial is one pass of the signing loop of Section G, whose masks are half as wide as ML-DSA's.
3. Shift once, to $z'=z+cr$. Compute the *hints*, the bits that let a verifier recover the trial's commitment $w$, and the remainder $u=Az'-2^{13}ct_1-2\gamma_2w$, with centered coefficients.
4. Apply the public test Acc: $|z'|\le Z$, $`-U<u\le U`$ in every coefficient, and at most $\omega$ hints are set. Release the signature if it passes. Otherwise refuse, and the host draws a new $\theta$.

Only the range of $t_1$ filters the tries, and nobody checks that the host named the first to pass. We compute 7.41 tries and 5.85 trials on average, and [50,000 runs](../../code/shared/shifted-keys/means.out) gave 7.42 and 5.87, with no refusal. A trial may also fail a test that reads only the challenge digest $\tilde c$, such as a cap of 136 bytes on the stream that expands it. A failed trial is followed by another under the same $r$, as in ML-DSA's signing loop. Apart from Section G's limit of 9,362 trials, an honest host's request is refused only after a trial has succeeded, at step 4.

Encoding follows FIPS 204: each coefficient of $z'$ is packed into 20 bits, and the hints into $\omega+8$ bytes. The verifier rejects any other encoding. As in ML-DSA verification, it recovers $w$ from the hints and checks that $\tilde c=H(\mu,w)$. After that it applies Acc's tests to $z'$ and $u$ and confirms that $t_1$ lies in its range.

The host ties $t_1$ to an account with a *link proof* (Appendix E of [the either-order protocol](../keys/either-order-signing.md)). The account commits to the top bits $h$ of $`t=2^{11}h+t_{lo}`$, where $`|t_{lo}|\le 1024`$. The proof shows that $2^{13}t_1+e'=2^{11}h+Ar$, with $|r|\le B$ and $|e'|\le 5120$.

### 1.1 Forging and linking

**Theorem S (signer D).** Let $A$ be uniform, and model the signer's hashes as random oracles that attackers may query in superposition.

(a) *Unforgeability.* With $\zeta=769{,}537$ and $\beta=120$ as in Section G, suppose that the verifier's limits satisfy $Z+\tau B\le\zeta-\beta$ and

```math
U+6144\,\tau\le\zeta-\beta.\tag{U}
```

Besides $t$, let the device export only further outputs of the hash that expands its seed into $\rho'$ and $K_0$, such as the secret salt of the one-message scheme. Then D satisfies Theorems 1, 2 and 3(a) with the same bounds, where $m$ denotes the number of ways a trial can fail. In the host-forgery game, the adversary hands over $(h,r,e')$ together with an opening of the account's commitment to $h$, and $`\varepsilon_{\mathrm{cr}}`$ also counts the probability that this commitment is opened in two ways. Hence, with the link proof's witness in hand, signing an unapproved message reduces to hash collisions, Module-LWE and SelfTargetMSIS, with the parameters of ML-DSA-87. The SelfTargetMSIS used is the variant for the two-layer challenge hash; [note 000007](../../../000007-verified-ml-dsa/README.md#the-hash-assumptions) relates it to the single-oracle version.

(b) *Unlinkability.* Take $N'$ keys from uniform seeds, independent of $A$ and the challenge hash, counting every key that can be enrolled, every *throwaway key* (the fresh key under which an output or a dummy signs), and one more. Let an honest host send one request per shifted key. The *view* of a request is $t_1$, the numbers of tries and trials, and the signature or refusal. With true randomness for $r$ and the masks, take the largest statistical distance between the views under two keys, over all pairs and all choices of message, which may depend on $t_1$ and the number of tries. Its mean over the keys and the challenge hash is at most the bound of Theorem 4,

```math
\mathrm{adv}_1=2\bar e_1+2\bar e_U+3\bar e_X+\varepsilon_H.
```

For the tests C87N of Section 1.2 and $N'\le 2^{100}$, we compute that the mean of $`\mathrm{adv}_1`$ over $A$ is at most $2^{-146.7}$. With seeded randomness, let each $\theta$ be uniform and stay unseen. In the unlinkability game of Section B, with each message named in advance if $r$ depends on it, an observer who holds every seed and sees $q_r\le\min(q_F,2^{500})$ views then has advantage at most

```math
q_r\,\mathrm{adv}_1+24\,q_F\sqrt{q_r}\,2^{-256},
```

where $q_F$ counts queries, honest ones included.

*Proof of (a).* D's output is computed from the trials' answers and values that the host knows, so the trial game of Section B covers it. The keys and masks are derived as in Section G from a salt that the host knows, so Lemmas 11, 12 and 13(a) give G0 to G2. After the first hop of Lemma 13(a), the further exports are uniform and independent of every $\rho'$ and $K_0$, so they are no help to a forger, as in the proof of Proposition 7(a). A test of $\tilde c$ is one more outcome, which the simulator computes from $\tilde c$.

For G3, put $\mathrm{lift}(t_1)=2^{13}t_1$, $x'=(z',-u)$ and $`V=\{|x_1|\le Z,\ |x_2|\le U\}`$. An accepted signature has $f(x')-2^{13}ct_1=2\gamma_2w$ by the definition of $u$, and its bytes are fixed by $(t_1,\tilde c,z',w)$, as in Lemma 10.

Now take a forgery for key $i$. Unless the commitment is opened in two ways, the $h$ handed over is the top bits of $t_i$. Every reduction holds the $t_i$ that it shows the adversary, and reads $`t_{lo}`$ from it. The link equation becomes $`2^{13}t_1=t_i+f(r,\,-(e'+t_{lo}))`$, so the generic shift has $|r|\le B$ and $`|e'+t_{lo}|\le 5120+1024=6144`$. Undoing it gives

```math
x=\big(z'-cr,\ c(e'+t_{lo})-u\big),\qquad Ax_1+x_2-ct_i=2\gamma_2w.
```

Each coefficient of a product with $c$ is a signed sum of $\tau$ coefficients, so the two conditions give $|x|\le\zeta-\beta$. This is G4, and $|cs|\le\beta$ gives the inclusion in Theorem 2. The proof of Theorem 3(a) uses nothing else.

*Proof of (b).* With true randomness the trials depend on $r$ only through $\mu$, and it makes no difference who adds $cr$. So the view is that of Theorem 4, for a procedure Rand that filters only $t_1$. We check its conditions, and those of Theorem 5, as in Lemma 15, with $N_1=N_2=2^{13}$ and the same $T$, $W_0$, $G_1$ and $G_2$.

*Rounding.* The intervals $2^{13}t_1+[-4095,4096]$ for $t_1\in[1,1022]$ are consecutive and lie in $[0,q)$. A box may be any interval of its length, so this gives (B1). We have $|ce|\le 4096\,\tau=245{,}760$, which is below $\gamma_2=261{,}888$. Since $`2\gamma_2<q/2`$, (B2) holds, and Lemma 9(e) applies. The lemma gives G5, and it shows that a view with a nonempty cell has $w=\mathrm{UseHint}(\mathsf{hint},Az'-2^{13}ct_1)$ for its vector of hints $\mathsf{hint}$. Acc reads only $A$, $c$ and the view, since $u$ is computed from them. Counting pairs $(z',\mathsf{hint})$, the number $`L_{\mathrm A}`$ of (B3) is

```math
L=L_z\sum_{i\le\omega}\binom{2048}{i},
```

where $L_z$ is the number of $z'$ that Acc admits, divided by the number of possible $z$.

*A test of $\tilde c$.* Let a fraction $`p_{\tilde c}`$ of the digests pass. Then $`\mathsf{P}_s`$ and $\mathsf{Q}$ vanish at the other digests, and G6 holds with $`p_D=p_{\tilde c}\,p_zp_X`$. The distances $e_1$ and $e_X$ become means over $c$ given that $\tilde c$ passes, a distribution that is independent of $A$, and Theorem 5 leaves it free. For the cap of 136 bytes, $`p_{\tilde c}`$ has [mean](stock-mldsa-proof.md#completeness) $1-2^{-87.7}$ over the oracle ch that expands $\tilde c$. It averages $2^{512}$ independent bits, so by Hoeffding's inequality it is below $1-2^{-80}$ with probability less than $e^{-2^{350}}$. We drop it from the figures.

*Vanishing slots.* Condition (B3) also asks Acc to refuse a $z'$ that vanishes in a *slot*, one of the 256 coordinates of the number-theoretic transform. Ours does not, so we split the views. Off the set of views with such a $z'$, Theorem 5 applies to the stricter test. On that set, we bound $`\Vert\mathsf{P}^c_s-\mathsf{Q}^c\Vert_1`$ by the sum of the two masses. By (B1), each value of $(z,r,u_r)$ fits at most one view, so each mass is at most the probability that $z+cr$ vanishes in some slot. Here $z$ is uniform on its box and independent of $r$, so Lemma 7, applied to each of the 7 components, bounds this by $256\,\mathrm{Mx}(G_1,1)^7$. Hence $\bar e_1$ gains the term

```math
\mathrm{dep}=\frac{2\cdot 256\,\mathrm{Mx}(G_1,1)^7}{p_Up_X},
```

which depends on neither $A$ nor the key. Theorem 4 reads only the whole distance $e_1$, so the split does not affect it.

*Seeded randomness.* Apply the hops of Lemma 13(b) to $\theta$, the salt, $K\Vert rnd$ and $\rho''$, which are 64-byte strings. These are four layers, or five if $\theta$ is first hashed with the message to another 64 bytes. The shifts of all tries are outputs of the layer above the salt, and add no layer. Each layer costs $`2q_F\sqrt{q_r}\,2^{-256}`$ on each side of the game, or $`20q_F\sqrt{q_r}\,2^{-256}`$ in all. Equal strings within a layer cost at most $5q_r^22^{-512}$ in all, which is below $`4q_F\sqrt{q_r}\,2^{-256}`$ for $q_r\le\min(q_F,2^{500})$. ∎

Part (a) concerns messages that were not approved. Lemma (second row) of [the either-order protocol](../keys/either-order-signing.md#forgery-in-the-one-message-scheme) rules out a second signature on a message already signed, assuming also Module-SIS at the bound $\zeta'=1{,}048{,}336$ of Section G. It treats the one-message scheme, at the tests C87N of Section 1.2, under any shifted key that the device computed for a request.

At $q_F=2^{128}$, the term for seeding grows from $2^{-123.4}$ for one request to $2^{-91.4}$ for $2^{64}$. Replacing $q_r$ views by those of throwaway keys, on both sides of a larger game, costs $`2q_r\,\mathrm{adv}_1`$. Rules for capping a loop or dropping a request cost nothing, if they read only the view. The hiding of the link proof is a separate term.

The view does not include the device's running time. In FIPS 204, the rejection sampler that expands the secret consumes a key-dependent number of hash blocks, which would make requests linkable. To avoid this, D reads two blocks for each polynomial; these prove insufficient with probability $2^{-638}$ per key. A trial that stops at its first failing test, as in our code, also shows by its time where it stopped. Part (a) lets the host see this, as one of the $m$ ways to fail, when $z$ is tested before the low part (Lemma 11). The view of part (b) shows failed trials only in their number.

### 1.2 Choosing the tests

Our main set of tests, **C87N**, takes $Z=507{,}783$, which no honest signature exceeds, with $U=392{,}960$ and $\omega=120$. A forgery then gives $|x_1|\le 753{,}543$ and $|x_2|\le 761{,}600$, against the limit of 769,417. The standard verifier admits larger $z'$ and $u$, and meets neither condition of part (a), so every row below uses our own. The proof of (a) does not use the number of hints. [A script](../../code/signing/device-shift-signer/sizes.py) computes these bounds and the sizes below, and scheme 1 of [our signers with shifted keys](../../code/shared/shifted-keys/) implements D with these tests.

Looser tests refuse less often, but they enlarge $L$, and the bound decays as $\log_2L$ nears the *slack*, $13\cdot1792-2048\log_2 1022$, which is the 2,821 spare bits of $r$. The table gives $`\mathrm{adv}_1`$ at $2^{64}$ keys, for all but $2^{-20}$ of the matrices.

| Tests | Key and signature, bytes | Refusal rate | $\log_2L$ | $`\mathrm{adv}_1`$ |
|-|-|-|-|-|
| $\omega=75$, as in ML-DSA-87 | 7,187 | 1% | 2,170 | $2^{-140.8}$ |
| $\omega=120$ (C87N) | 7,232 | $2^{-40}$ | 2,365 | $2^{-140.8}$ |
| $\omega=144$ | 7,256 | $2^{-41}$ | 2,458 | $2^{-131.8}$ |
| Any hints, sent as a bitmap | 7,360 | $2^{-41}$ | 3,759 | vacuous |
| C87S | 7,128 | $2^{-39}$ | 1,147 | $2^{-140.8}$ |

**C87S** is C87N with the tests on $z'$ tightened: it has $Z=393{,}215$, and at most 113 coefficients may lie outside $[-2^{18},2^{18})$. The signature then encodes $z'$ modulo $2^{19}$, at 19 bits a coefficient, and adds a 120-byte list of the exceptions in the same format as the hints. Outside the interval, each residue belongs to at most one value whose size is at most $Z$. The verifier refuses any listed coefficient for which no such value exists, and parses the list the way it parses hints. With these checks the encoding is again unique.

The refusal rates are [estimates](../../code/signing/device-shift-signer/refusals.py) for uniform rounding errors, averaged over challenges. The test on $u$ contributes at most $2^{-40.9}$, by a union bound, and the figures for counts rest on sampling.

### 1.3 What a retry would cost (sketch)

A device that signed again under the same $r$ until Acc passed would weight each $(r,e)$ by the inverse of its rate of passing. Each refusal seen would also depend on one more signature under $r$, and Theorem 5 covers only one.

A single retry has distance at most $`\min(\mathrm{adv}_1+2\varepsilon',\mathrm{adv}_2)`$, where $\varepsilon'$ is the largest refusal rate of a key under the given $A$, since the view changes only if the first signature is refused, and $`\mathrm{adv}_2`$ is the distance for two signatures under one $t_1$. For C87S we estimate that it would square the refusal rate, to about $2^{-78}$, and weaken our guarantee from $2^{-140.8}$ to about $2^{-38}$.

Bounding $`\mathrm{adv}_2`$ is open. Section H conjectures a bound for two replies, at its own ranges. The analog here would need $2\log_2L$ to be below the slack, which holds for C87S and fails for C87N.

## 2. Terms of the bound

The three distances in $`\mathrm{adv}_1`$ measure how far the key affects the whole output ($\bar e_1$), the shifted key alone ($\bar e_U$) and the rate at which trials succeed ($\bar e_X$). The term $\varepsilon_H$ pays for showing the observer the whole challenge hash. We [evaluate them](../../code/signing/device-shift-signer/) for C87N in double precision.

At $2^{30}$ keys, and for all but $2^{-20}$ of the matrices, $\bar e_1$ is at most $\mathrm{dep}=2^{-147.7}$ plus the four summands of Theorem 5. These are about $2^{-142}$ (low), $2^{-199}$ (cut), $2^{-176}$ (mid) and $2^{-196}$ (top). Also $\bar e_U\le 2^{-169}$, while $\bar e_X$ and $\varepsilon_H$ are below $2^{-229}$. Only top depends on $L$, and the two largest terms do not depend on the number of keys, so the bound stays flat over a wide range.

| Keys $N'$ | Up to $2^{80}$ | $2^{94}$ | $2^{100}$ | $2^{128}$ |
|-|-|-|-|-|
| $`\mathrm{adv}_1`$, mean over $A$ | $2^{-146.7}$ | $2^{-146.7}$ | $2^{-146.7}$ | $2^{-125.9}$ |
| $`\mathrm{adv}_1`$, all but $2^{-20}$ of $A$ | $2^{-140.8}$ | $2^{-133.9}$ | $2^{-127.9}$ | $2^{-99.9}$ |

The second row pays for Markov's inequality, which we apply to each summand with its own share of the $2^{-20}$. That costs a factor $2^{21}$ on low, $2^{26}$ on cut, which leads at $2^{128}$ keys, and $2^{13}$ on the summands for mid and top, which are square roots. In the first, $2^{-146.7}$ is almost entirely $`2\,\mathrm{dep}`$, the price of not testing whether $z'$ vanishes in a slot.

These bounds certify no particular matrix or pair of keys. If someone picks the worst of $2^{20}$ or $2^{40}$ seeds for $A$, the bound on the mean at $2^{64}$ keys becomes $2^{-141.8}$ or $2^{-121.8}$.
