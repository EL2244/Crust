# Barriers to linear and black-box merging of hiding proofs

In Tachyon, [anyone can merge](../../goals.md#r26) two zero-knowledge proofs into one, without knowing either witness. The old proofs can then be [stripped away](../../goals.md#r27), and the merge itself leaves nothing on chain. This works by [recursion](../../07-recursion.md): each merge folds 32-byte curve commitments together, and the hashing and curve arithmetic are proved in a circuit.

Could a scheme do as well without curves, and with no verifier or oracle in its circuit? [Conjecture 1](../../13-open-problems.md) says that it must pay with a commitment for each proof merged, a security loss exponential in the depth, or the work of verifying each proof. The first cost would hurt, because a lattice commitment typically takes kilobytes. Our target is 64 on-chain bytes per proof. By [our count](../../code/shared/tachyon-sizes), a merged payment in Tachyon keeps 32 bytes in place of its proof, plus 20 as its share of the *final proof* that covers a full block.

Here we look for evidence of that first cost. We find barriers for schemes whose checks are linear, and for schemes that treat hashes and commitments as black boxes. All of them are asymptotic, and for a fixed relation none excludes the target when 4,096 proofs are merged.

Merges form a tree, with the original proofs as its *leaves* and the merges as its *nodes*. Each leaf has a short *stub*, which stays on chain, and a long *body*, which is needed only until the leaf is merged. We call a homomorphic commitment a *label*. Two ideas do most of the work.

**A linear check is a decryption equation.** The natural lattice scheme makes the body a short vector $z$, and checks that $Mz=y$ for a target $y$ derived from the statement and the stub. Merging is then just addition. But now anyone can choose a random $s$ and send a noisy copy $c$ of $M^Ts$. Whoever holds $z$ computes $\langle c,z\rangle\approx\langle s,y\rangle$, a value that the sender also knows. The statement and stub have become a public key, and the body is its secret key.

Theorem 1 is a security reduction for this kind of encryption. Under LWE, it turns an attacker into a quantum algorithm that finds a solution of $Mz=y$, with a somewhat looser bound on its length. Such a solution is a substitute body, made from public data.

Theorem 2 draws the consequence, for checks that stay sound at the looser bound and matrices for which LWE is hard. Either the statement and stub are a secure public key, or the stub alone convinces a quantum verifier noticeably often. (Any other bits in the body count as part of the stub.) For a language that is hard on average for quantum computers, with a short statement and a stub of a few dozen bytes, either would be remarkable. The key would be post-quantum, and an ML-KEM-512 public key has 800 bytes. CSIDH, the isogeny scheme of [Castryck, Lange, Martindale, Panny and Renes](https://eprint.iacr.org/2018/383), has keys of 64 bytes, but its quantum security at that size is [debated](../../01-tachyon.md#the-scope-of-these-notes). Only the key would be short: our ciphertexts are far longer than theirs (Section H).

**An oracle's string that the verifier did not compute was paid for in bits.** Suppose that labels are random strings, which an oracle adds on request. A verifier that is given the labels of $u$ and $u+v$ can subtract, and so holds three labels for the price of two. But if $u$ and $v$ are unrelated secrets, it cannot hold them for the price of one. Lemma 5 shows that, however cleverly the proof is encoded, each label beyond the verifier's own reach costs its full length, less a term logarithmic in the number of oracle queries.

Theorem 3 applies this to schemes that are sound and hiding against attackers with limited queries but unlimited computation. It assumes *locality*: nobody else learns more about a leaf's oracle queries than the leaf's check shows. Take soundness error $2^{-\lambda}$, let $q'$ queries make and check one leaf, and let $k$ be of order $\lambda/\log_2 q'$. Then, roughly, one of three things holds.

- The verifier reads nearly a label's worth of bits per leaf.
- The verifier often revisits more than $k$ of the oracle values used by some leaf.
- The language is of a special kind: its false statements have non-uniform refutations, of size polynomial in $k!$ and the scheme's running time.

**Nodes that forget.** A merge *forgets* if its output is shorter than its inputs' labels together. Theorem 5 counts bits in the same way for a random oracle's challenges. If very many nodes each keep too few bits to name an unpredictable oracle query, the verifier seldom repeats such a query. Under conditions on how nodes use the oracle, the prover might then as well choose those challenges itself. Soundness survives, and completeness on sampled statements falls by about the fraction of nodes that the verifier can afford to visit.

Theorem 4 looks at nodes that use no challenge. Such a node might add up public certificates, each a vector of $m$ integers, to show that a label commits to something short. Suppose that soundness is argued as in the batch arguments of [Waters and Wu](https://eprint.iacr.org/2022/336), with a setup that secretly singles out one leaf and lets its value be decoded from a label. If decoding stays additive for certificates of up to $m$ times one leaf's norm, then $m$ must be nearly the number of leaves, or more. Theorem 6 of [our batch arguments from LWE](../short-proofs/coinless-lwe-batching.md) is a bound of the same kind. Whether a forgetting node must keep $\lambda$ bits, or needs a challenge at all, remains open (Sections F and G).

**Where the barriers stop.** To exclude correlation $2^{-128}$, Theorem 1 asks for an LWE advantage below $2^{-258}$, which is smaller than our yardsticks vouch for. At the query counts of Section H, "nearly a label's worth" is 21.8 bytes for a 32-byte label. The target also allows a final proof of 100 kB, which alone supplies 24.4 bytes for each of 4,096 leaves. With labels of kilobytes, Theorem 3's first outcome would exceed the target, but its second need not, since it counts oracle values and not bytes. For queries with 128 bits of entropy, Theorem 5 needs at least 7,654 nodes, and a tree of 4,096 leaves has too few. We come closest in Corollary 3, which assumes that certain of a leaf's queries have high entropy. At the most favorable query count it gives 39 to 86 bytes per leaf beyond the proof, though its conclusion too is asymptotic.

Theorems 1 and 2 cover quantum attackers, and Theorems 3 and 5 cover classical queries. A scheme that hashes inside a circuit, as Tachyon does, escapes Theorems 3 and 5. Real commitments also escape Theorem 3, since one can make up a valid label without asking any oracle. And Theorems 2, 3(b) and 5 use soundness only against false statements. They are vacuous if every statement is true, and do not treat knowledge soundness, which a payment needs.

**Related barriers.** [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) show that a random oracle alone does not give zero-knowledge incrementally verifiable computation, and [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) that succinct arguments cannot prove general computations that query it. [Chalkias, Garillot, Kondi and Nikolaenko](https://eprint.iacr.org/2021/350) give evidence that Schnorr signatures cannot be aggregated below half their size while the hash stays a black box. Theorem 3 also has relatives among lower bounds for signatures ([Barak and Mahmoody](https://eprint.iacr.org/2008/033); [Chayet, Haitner, Marty and Yogev](https://eprint.iacr.org/2026/2237)), succinct arguments ([Chiesa and Yogev](https://eprint.iacr.org/2020/1427); [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178)) and zero-knowledge PCPs ([Mahmoody and Xiao](https://eprint.iacr.org/2012/229)).

## A. Setting

Let $\lambda$ be the security parameter, $\mathcal{R}$ an NP relation with language $\mathcal{L}$, $G$ a random oracle, $pp$ a uniform public string and $n$ the number of leaves. Symbols not introduced in this section are local to the sections that use them. We write $\log$ for $\log_2$.

A *mergeable hiding accumulation scheme* works on *objects*. An object has a list $X$ of statements, on-chain data and a body. The on-chain data are the stubs of its leaves, any stubs of its nodes, and the shape of its tree. There are five algorithms, all with access to $pp$ and the oracles.

- $\mathsf{Leaf}(x,w)$ takes a statement and a witness, and outputs a stub $st$ of $\sigma$ bits and a body $o$.
- $\mathsf{Merge}$ maps objects to an object.
- $\mathsf{Check}$ accepts or rejects one object. An object that it accepts is *valid*.
- $\mathsf{Seal}$ maps an object to a *final proof* $\pi$, which is not merged again.
- The verifier $V$ reads $X$, the on-chain data and $\pi$.

We ask for three properties.

*Completeness.* The output of $\mathsf{Leaf}$ on $(x,w)\in\mathcal{R}$ is valid. Any valid objects, with repeats allowed, merge to a valid object and seal to an accepted proof. This covers objects that were not made honestly, since they come from strangers. Section C takes completeness to be perfect, and Sections E and F allow an error $\gamma$.

*Soundness* with error $\varepsilon$. An adversary with stated resources outputs $X$, on-chain data and $\pi$. The probability that $V$ accepts while some $x\in X$ is outside $\mathcal{L}$ is at most $\varepsilon$.

*Hiding* with error $\zeta$. An efficient simulator $\mathsf{Sim}(x)$ outputs $(pp,st,o)$ and answers oracle queries. For each $(x,w)\in\mathcal{R}$, a distinguisher tells this from $\mathsf{Leaf}(x,w)$ with the real oracles with advantage at most $\zeta$. So the body too must hide the witness, because it is handed to whoever merges.

Our *target* is the one set beside [Conjecture 1](../../13-open-problems.md): at most 64 on-chain bytes per leaf besides its statement, and bodies of at most 1 MB. We allow a final proof of at most 100 kB, and take $n=4{,}096$.

## B. Encrypting to a short vector

We want to encrypt to a pair $(M,y)$ so that anyone who can decrypt must know a short solution of $Mz=y$. This should hold even when $y$ is chosen maliciously, after $M$.

The sender publishes a noisy copy $c$ of $M^Ts$, and rounds $\langle s,y\rangle$ to a key bit. We use the randomized rounding of [Benhamouda, Blazy, Ducas and Quach](https://eprint.iacr.org/2017/997), in which the bit is $\pm 1$ with mean $\cos(2\pi\langle s,y\rangle/q)$. The holder of $z$ predicts this bit by $\cos(2\pi\langle c,z\rangle/q)$. As a function of $c$, that prediction is a pure wave, and its frequency is the secret $z$.

Any other predictor is a sum of waves. A wave of frequency $w$ is uncorrelated with the key bit unless $Mw=\pm y$, and the noise washes it out unless $w$ is short. So whatever success a predictor has comes from short solutions in its spectrum. A quantum computer can sample from a function's spectrum, and that is our extractor. Fourier sampling plays a similar part in the quantum reduction from SIS to LWE of [Stehlé, Steinfeld, Tanaka and Xagawa](https://eprint.iacr.org/2009/285), which builds on [Regev](https://doi.org/10.1145/1060590.1060603)'s, and in the reductions of [Chailloux and Hermouet](https://eprint.iacr.org/2025/1857) for inhomogeneous SIS.

There is one catch. The correlation is a weighted sum of Fourier coefficients, whereas sampling sees their squares, the *Fourier mass*. A predictor might spread its success over exponentially many tiny coefficients, with almost no mass in all. We show that such a predictor could be used to tell LWE samples from uniform ones.

### Noise washes out long frequencies

In this section $w$ is a vector, not a witness. Let $\omega=e^{2\pi i/q}$. For $`w\in\mathbb{Z}_q^m`$, let $|w|$ be the Euclidean norm of its representative in $[-q/2,q/2]^m$. The discrete Gaussian $D_r$ is the distribution on $\mathbb{Z}^m$ proportional to $\exp(-\pi|e|^2/r^2)$. Averaging over this noise multiplies a wave of frequency $w$ by

```math
\phi_r(w)=\mathbb{E}_{e\sim D_r}\,\omega^{\langle w,e\rangle}.
```

For continuous noise this would be exactly $\exp(-\pi r^2|w|^2/q^2)$. For discrete noise it is larger, by a factor of almost two for a coordinate at $q/2$. Subtracting a small constant from $r^2$ covers the difference in every dimension.

**Lemma 1 (Gaussian transform).** The function $\phi_r$ is real and even. For $r>0$, $\phi_r(w)\ge\exp(-\pi r^2|w|^2/q^2)$. For $r\ge 1.03$,

```math
\phi_r(w)^2\le\exp(-2\pi(r^2-0.883)|w|^2/q^2).
```

*Proof.* Since $\phi_r$ is a product over coordinates, we treat one. Put $t=|w_i|/q\in[0,1/2]$, $a=\pi r^2$, $\rho=e^{-a}$ and $v=2at\in[0,a]$. By Poisson summation, this coordinate's factor is

```math
\frac{\sum_ke^{-a(k-t)^2}}{\sum_ke^{-ak^2}}=e^{-at^2+H(v)},\qquad\text{where}\quad e^{H(v)}=\frac{\sum_k\rho^{k^2}e^{kv}}{\sum_k\rho^{k^2}}.
```

Grouping $k$ with $-k$ replaces $e^{kv}$ by $\cosh(kv)\ge 1$. So $H\ge 0$, which is the lower bound. For the upper bound it suffices to show that $H(v)\le 4t^2\ln 2$. The squared factor is then at most $\exp(-2\pi t^2(r^2-4\ln 2/\pi))$, and $`4\ln 2/\pi<0.883`$. We show that $H$ is convex as a function of $v^2$, so that only the endpoint $v=a$ needs checking.

Jacobi's triple product gives $`H=\sum_{j\ge 1}h_j`$, where $a_j=(2j-1)a$ and

```math
h_j(v)=\ln(1+e^{v-a_j})+\ln(1+e^{-v-a_j})-2\ln(1+e^{-a_j}).
```

Let $\Lambda(x)=1/(1+e^{-x})$, so that $\Lambda'=\Lambda(1-\Lambda)$. Then $h_j(0)=0$, and

```math
h_j'(v)=\Lambda(v-a_j)-\Lambda(-v-a_j),\qquad h_j''(v)=\Lambda'(v-a_j)+\Lambda'(-v-a_j).
```

We claim that $vh_j''\ge h_j'$ on $[0,a]$. First let $v\ge 2$. Since $v\le a_j$, we have $\Lambda(v-a_j)\le 1/2$, and so $vh_j''\ge v\Lambda(v-a_j)/2\ge\Lambda(v-a_j)\ge h_j'$.

Now let $v\le 2$. The derivative $\Lambda'''=\Lambda(1-\Lambda)(1-6\Lambda+6\Lambda^2)$ is non-negative for arguments below $-\ln(2+\sqrt{3})>-1.32$. Our arguments are at most $2-3.33$, because $a\ge\pi\cdot 1.03^2>3.33$. So $h_j'''=\Lambda''(v-a_j)-\Lambda''(-v-a_j)\ge 0$. Thus $h_j'$ is convex on $[0,2]$ with $h_j'(0)=0$, and the claim follows.

By the claim, $h_j'(v)/v$ does not decrease, so $h_j$ is convex as a function of $v^2$. It vanishes at 0, and therefore $H(v)\le(v/a)^2H(a)=4t^2H(a)$. Finally, comparing term by term gives

```math
e^{H(a)}=\frac{2\sum_{k\ge 0}\rho^{k(k+1)}}{1+2\sum_{k\ge 1}\rho^{k^2}}<2.
```

So $H(v)\le 4t^2\ln 2$. ∎

### From a predictor to a short vector

An *instance* is a tuple $(M,y,aux,\psi)$ from any joint distribution. Here $`M\in\mathbb{Z}_q^{l\times m}`$ and $`y\in\mathbb{Z}_q^l`$. The value $aux$ is classical, and includes any randomness and oracles. The unit vector $\psi$ holds the attacker's quantum advice and ancillas, and we have only one copy of it. (A mixed state is a mixture of such instances.) A width $r\ge 1.03$, a norm bound $K$ and a noise distribution $\chi'$ may all depend on the classical part.

A *ciphertext* is $c=M^Ts+e'+e\bmod q$, with $s$ uniform in $`\mathbb{Z}_q^l`$, $e'\sim\chi'$ and $e\sim D_r$. The noise $e'$ is there for the LWE assumption, and $e$ to wash out long frequencies. Put $\theta(s)=2\pi\langle s,y\rangle/q$. The ciphertext's *key bit* is $k=\pm 1$ with mean $\cos\theta(s)$, drawn with fresh randomness.

A *predictor* applies a unitary $\sum_c|c\rangle\langle c|\otimes U_c$ to $c$ and $\psi$, and measures $Z$ on one qubit to get $\pm 1$. Every quantum algorithm that guesses a bit from $c$ has this form. The operator $O_c=U_c^{\dagger}ZU_c$ is Hermitian and unitary, and one use of it takes one run of the predictor and one of its inverse. For a deterministic classical predictor, one can think of $O_c$ as just its answer. The predictor's *correlation* is the mean of its output times the key bit,

```math
\epsilon=\mathbb{E}[\langle\psi|O_c|\psi\rangle\cos\theta(s)].
```

From a predictor we build two algorithms. The *extractor* $\mathcal{E}$ prepares the state $q^{-m/2}\sum_c|c\rangle O_c\psi$, applies the inverse Fourier transform over $`\mathbb{Z}_q^m`$, and measures a frequency $w$. It outputs whichever of $\pm w$ is a preimage of $y$ under $M$, if either is.

The *distinguisher* $\mathcal{D}(u)$ asks whether shifting $u$ by $M^Ts$ changes the prediction as the key bit of $s$ says it should. It draws a uniform $s$, a key bit $k$ for it, and $e_1,e_2\sim D_r$. It runs a Hadamard test of $`O_{u+e_1}O_{u+M^Ts+e_2}`$ on $\psi$, and outputs the outcome times $k$. (The Hadamard test of a unitary $U$ gives $\pm 1$ with mean $\mathrm{Re}\langle\psi|U|\psi\rangle$. It lets us multiply two predictions with one copy of the advice.) Let $\mathrm{Adv}$ be the absolute difference in $\Pr[\mathcal{D}=1]$ between an LWE sample $u=M^Ts'+e'$ and a uniform $u$.

We take sampling and Fourier transforms to be exact. Approximation errors would add to $\mathrm{Adv}$ and to the extractor's failure probability. The extractor runs the predictor in superposition, and so is quantum even when the predictor is classical, though the distinguisher can then just multiply two answers. Time counts the gates of a reversible circuit. A read from memory may cost as many gates as the memory has cells, unless memory can be addressed in superposition.

**Theorem 1 (Fourier mass).** Let a predictor have correlation $\epsilon$, and put $\mathrm{tail}=\mathbb{E}\exp(-2\pi(r^2-0.883)K^2/q^2)$. Then $\mathcal{E}$ outputs $w$ with $Mw=y\bmod q$ and $|w|\le K$ with probability at least

```math
\epsilon^2-2\mathrm{Adv}-\mathrm{tail}.
```

If $2y\ne 0$ always, the bound is $2(\epsilon^2-2\mathrm{Adv})-\mathrm{tail}$.

*Proof.* We compute the distinguisher's mean output on both kinds of input. Fix an instance, and let $`F(u)=\mathbb{E}_eO_{u+e}`$, a Hermitian operator. The mean output of $\mathcal{D}(u)$ is

```math
A(u)=\mathbb{E}_s\,\mathrm{Re}\langle\psi|F(u)F(u+M^Ts)|\psi\rangle\cos\theta(s).
```

Outputs are $\pm 1$, so the overall mean of $A$ differs by at most $2\mathrm{Adv}$ between the two distributions of $u$.

First let $u=M^Ts'+e'$. Then $s''=s+s'$ is uniform and independent of $s'$, and $\cos\theta(s)=\cos\theta(s')\cos\theta(s'')+\sin\theta(s')\sin\theta(s'')$. Let $`C=\mathbb{E}_sF(M^Ts+e')\cos\theta(s)`$, and let $S$ be the same with the sine. Both are Hermitian, so the mean over $s'$ and $s''$ is $\Vert C\psi\Vert^2+\Vert S\psi\Vert^2\ge\langle\psi|C|\psi\rangle^2$. Averaging over $e'$ and the instance, Jensen's inequality gives $\mathbb{E}A\ge\epsilon^2$.

Now let $u$ be uniform. Write $O_c=\sum_w\hat{O}(w)\omega^{\langle w,c\rangle}$, where $\hat{O}(w)=q^{-m}\sum_cO_c\omega^{-\langle w,c\rangle}$ and so $\hat{O}(-w)=\hat{O}(w)^{\dagger}$. Then $F(u)=\sum_w\phi_r(w)\hat{O}(w)\omega^{\langle w,u\rangle}$, and for any shift $v$,

```math
\mathbb{E}_uF(u)F(u+v)=\sum_w\phi_r(w)^2\hat{O}(w)^{\dagger}\hat{O}(w)\omega^{\langle w,v\rangle}.
```

Take $v=M^Ts$. Averaging over $s$ leaves only solutions, since $`\mathbb{E}_s\,\omega^{\langle Mw,s\rangle}\cos\theta(s)=N(w)/2`$ with $N(w)=[Mw=y]+[Mw=-y]$. Hence

```math
\mathbb{E}_uA(u)=\frac{1}{2}\sum_wN(w)\,\phi_r(w)^2P(w),\qquad P(w)=\Vert\hat{O}(w)\psi\Vert^2.
```

The component of the extractor's state at $w$ is $\hat{O}(w)\psi$, so $P$ is the distribution of its measurement. Terms with $|w|\le K$ and $N(w)>0$ are successes, and have $\phi_r^2\le 1$. In terms with $|w|>K$, Lemma 1 bounds $\phi_r^2$ by the exponential in $\mathrm{tail}$. So $`\mathbb{E}A\le(N_{\mathrm{max}}/2)(\Pr[\text{success}]+\mathrm{tail})`$, where $`N_{\mathrm{max}}`$ bounds $N$. We can take $`N_{\mathrm{max}}=2`$, or 1 if $2y\ne 0$. Comparing the two means gives the theorem. ∎

The square is costly: to exclude correlation $2^{-128}$, we ask for an LWE advantage below $2^{-258}$. The loss in length is mild. At that correlation and the parameters of Section H, $K$ is about 11 times the bound on an honest solution.

### The encryption scheme

We can afford noise of width up to $q/2\beta$, where $\beta$ bounds the honest solution, and still leave its holder a constant correlation.

**Lemma 2 (holder).** Let $`\chi'=D_{r'}`$, $Mz=y$ and $|z|\le\beta$. Then

```math
\mathbb{E}[k\cos(2\pi\langle c,z\rangle/q)]\ge\frac{1}{2}\exp(-\pi(r^2+r^{\prime 2})\beta^2/q^2).
```

For $r,r'\le q/2\beta$ this is at least $\alpha=e^{-\pi/2}/2>0.1039$.

*Proof.* Modulo $2\pi$, we have $2\pi\langle c,z\rangle/q=\theta(s)+\xi$, where $\xi$ is symmetric and independent of $s$. So the mean is $`\mathbb{E}\cos^2\theta(s)\cdot\phi_r(z)\phi_{r'}(z)`$, and $\mathbb{E}\cos^2\theta(s)=(1+[2y=0])/2$. Apply Lemma 1. ∎

Repetition turns this correlation into reliable decryption. To encrypt $b=\pm 1$, the algorithm $`\mathsf{Enc}_t(M,y,r,r';b)`$ draws $t$ independent ciphertexts $c_i$ with key bits $k_i$, taking $`\chi'=D_{r'}`$, and outputs the pairs $(c_i,bk_i)$. The holder of $z$ outputs the sign of $\sum_ibk_i\cos(2\pi\langle c_i,z\rangle/q)$. We call the ratio $g=K/\beta$, between the extracted length and the honest one, the *gap*.

**Lemma 3 (extractable encryption).** Let $q\ge 2.06\beta>0$, $r=q/2\beta\ge r'$ and $K=g\beta$.

(a) A holder of $z$ with $Mz=y$ and $|z|\le\beta$ errs with probability at most $e^{-t\alpha^2/2}$.

(b) Let a quantum attacker have $|\Pr[1\mid b=1]-\Pr[1\mid b=-1]|=\delta$. Then an extractor that runs it once forward and once backward outputs $w$ with $Mw=y$ and $|w|\le g\beta$, with probability at least $(\delta/t)^2-2\mathrm{Adv}-e^{-0.26g^2}$. Here $\mathrm{Adv}$ is the advantage of $\mathcal{D}$ for the predictor in the proof.

*Proof.* (a) The terms of the sum are independent, lie in $[-1,1]$ and have mean $b\alpha'$ with $\alpha'\ge\alpha$. Apply Hoeffding's inequality.

(b) Let the hybrid $H_j$ carry $-k_i$ in the first $j$ positions and $k_i$ in the rest. The predictor's $aux$ holds a uniform position $j$, a uniform sign $\eta$, and the other $t-1$ pairs as in $H_j$. On input $c$ it puts $(c,\eta)$ at position $j$, gets the attacker's output $a=\pm 1$, and returns $\eta a$. The event $\eta=k$ has probability $1/2$ independently of $(c,k)$, so

```math
\mathbb{E}[k\eta a]=\frac{1}{2}\mathbb{E}[a\mid H_{j-1}]-\frac{1}{2}\mathbb{E}[a\mid H_j].
```

This averages to $\pm\delta/t$ over $j$. Also $r\ge 1.03$ and $2\pi(1/4-0.883/2.06^2)>0.26$. Apply Theorem 1. ∎

The constant 0.26 is for the smallest modulus allowed. The same proof gives $2\pi(1/4-0.883\beta^2/q^2)$ in its place, here and in Section C with $\beta$ the largest bound in use, and this exceeds 1.57 once $q\ge 100\beta$. Section H uses that value, and finds gaps of 10.65 and 11.2 at $\lambda=128$. At $q=2.06\beta$ they would be about 26 and 27.

Suppose that $M$ is uniform in the public string, that $\beta$ is fixed, and that an efficient adversary picks $y$ after seeing $M$. Running $\mathcal{D}$ after that adversary gives a distinguisher for decision LWE with noise $`D_{r'}`$. So for $g=\omega(\sqrt{\log\lambda})$ and $t=\lambda$, quantum-hard LWE makes the scheme an *extractable witness encryption* with a gap: a solution of length $\beta$ decrypts, and a quantum extractor gets one of length at most $g\beta$ from any successful attacker. The scheme is a tool for proofs: for a decryption error of $2^{-128}$, Lemma 3(a) asks for 16,425 ciphertexts per bit.

Why not use plain dual-Regev encryption, which sends $c_0=\langle s,y\rangle+e_0+b\lfloor q/2\rfloor$ for a bit $b$? For honestly generated keys, [Ananth, Poremba and Vaikuntanathan](https://eprint.iacr.org/2023/325) and [Ananth, Hu and Huang](https://eprint.iacr.org/2024/738) do extract short preimages from its attackers. But our $y$ may be malformed. Someone who picks a short $z$ and publishes $y=Mz/3\bmod q$ can decrypt from $3c_0-\langle c,z\rangle$, without knowing a short preimage of $y$ ([a run](../../code/recursion/mergeable-hiding-accumulation/fourier_toys.out) shows it). Benhamouda, Blazy, Ducas and Quach explain why: ordinary rounding is a square wave, which has a third harmonic and every other odd one. They chose the cosine because it has only the first. They also build a relaxed witness encryption from it, for languages of LWE ciphertexts, again with a gap: a witness for an honest word decrypts, and words far from the lattice hide the message, statistically. What we add is extraction, which says something even when a short solution exists.

## C. Linear verification with a short stub

We now use a leaf as the key of this encryption scheme. If the encryption is insecure, the extractor can rebuild a passable body from the public part of the leaf, and so a verifier could do without the body.

A scheme has *linear leaves with $a$ side bits* if a leaf's body is $o=(aux,z)$, where $aux$ has $a$ bits, and is checked as follows. From $(pp,x,st,aux)$ and $G$, the algorithm $\mathsf{Check}$ deterministically derives $(M,y,\beta)$ with $`0<\beta\le q/2.06`$. It accepts if and only if $Mz=y$ and $|z|\le\beta$.

An extracted vector may be longer than an honest one, so we need soundness at a looser bound. Let $`\mathsf{Check}_g`$ be the same check with the bound $g\beta$. Consider quantum adversaries of time $T$, with quantum access to $G$ and one copy of their advice. Let $\varepsilon_g(T)$ bound the probability that one outputs a false $x$ and a leaf that passes $`\mathsf{Check}_g`$. That $\varepsilon_g$ is small is an extra hypothesis, since completeness does not promise that such a leaf can be sealed. Lemma 4 derives it in one case.

We also need LWE to be hard for the matrices of honest leaves. Fix an efficient sampler of $(x,w)\in\mathcal{R}$. Let $\mathrm{Adv}(T)$ bound such an adversary's advantage, given an honest $(pp,x,st,aux)$, in telling $M^Ts+e'$ from uniform, for uniform $s$ and $`e'\sim D_{q/2\beta}`$. If $M$ is uniform in $pp$ and $\beta$ is fixed, this is an advantage against decision LWE, because the reduction can make the leaf itself. The same reduction covers an $M$ whose entries are uniform values of $G$ at distinct inputs fixed by $pp$, since it can plant them at the start. If $M$ is the coefficient matrix of a uniform matrix over $`\mathbb{Z}_q[X]/(X^d+1)`$, the problem is Module-LWE. For any other $M$, it is a hypothesis on the scheme that $\mathrm{Adv}$ is small.

The reduction must also supply $G$, and so we take advice that does not depend on $pp$ or $G$. If the attacker makes $Q$ quantum queries, $\mathcal{D}$ makes about $4Q$, and [a simulation by a random polynomial](../quantum-proofs/quantum-oracle-kit.md#k6-reductions) takes about $64Q^2$ multiplications, or $2^{134}$ at $Q=2^{64}$. LWE must then be hard at that size, unless its distinguishers have a random oracle of their own, or a quantum-secure PRF stands in for $G$ and adds its advantage.

Linear leaves give a public-key encryption scheme in which all users share $(pp,G)$. The public key is $(x,st,aux)$, of $|x|+\sigma+a$ bits, and the secret key is $z$. Encryption is $`\mathsf{Enc}_t`$ with $r=r'=q/2\beta$.

**Theorem 2 (a short key or a short proof).** For a scheme with linear leaves, this encryption has decryption error at most $e^{-t\alpha^2/2}$. For every IND-CPA attacker of time $T$ and advantage $\delta$, there is a quantum verifier $V'$ of time $T'=2T+\mathrm{poly}$, using the attacker's advice, that reads only $(pp,x,st,aux)$ and has the following properties.

(i) It accepts an honest leaf with probability at least $(\delta/t)^2-2\mathrm{Adv}(2T')-e^{-0.26g^2}$, over $pp$, $G$, $(x,w)$ and all randomness.

(ii) A cheater of time $T''$ makes it accept a false $x$ with probability at most $\varepsilon_g(T''+T')$.

(iii) Its proof $(st,aux)$ can be simulated from $x$ with error $\zeta$.

In particular, let $t=\lambda$ and $g=\omega(\sqrt{\log\lambda})$, and let $\varepsilon_g$, $\mathrm{Adv}$ and $\zeta$ be negligible for polynomial time. Then either the encryption is secure, or $(st,aux)$ alone is a non-interactive zero-knowledge argument of $\sigma+a$ bits, whose average completeness is noticeable for infinitely many $\lambda$. Its zero knowledge holds against the distinguishers, classical or quantum, for which hiding is assumed.

*Proof.* Honest leaves are valid, so Lemma 3(a) bounds the decryption error. The verifier $V'$ runs the extractor of Lemma 3(b), with $G$ as part of the instance, to get a vector $z'$. It then runs $`\mathsf{Check}_g`$ on the body $(aux,z')$. Lemma 3(b) gives (i). A cheater followed by the extractor is an adversary against $`\mathsf{Check}_g`$ with the same success, which gives (ii). The pair $(st,aux)$ is a function of $(st,o)$, which gives (iii). ∎

The content of the theorem lies in the two lengths, $|x|+\sigma+a$ and $\sigma+a$. At larger sizes both outcomes are familiar, since LWE gives public-key encryption and a random oracle gives succinct zero-knowledge arguments.

At concrete sizes the theorem is a trade-off for each $T$: either keys are secure up to time $T$, or a verifier of about that time has completeness about $(\delta/t)^2$. A scheme whose bodies could be rebuilt in time $2^{60}$ would give neither 128-bit encryption nor a useful verifier. That is why the theorem does not bound $\sigma$ at the target.

It is also silent on checks that are sound only at the exact norm, and on side bits as long as a label. Whether a constant gap would do, and whether the square can be avoided for attackers that can be rerun, are open.

The second outcome is strong only for a language that is hard on average. It holds trivially if $\mathcal{L}$ can be decided in quantum polynomial time, as when every statement has a witness. It is even enough that a quantum algorithm accepts the sampled statements noticeably often, and a cheater's false ones negligibly often. Now suppose that quantum algorithms cannot tell the sampled true statements from efficiently sampled false ones, as for the hard languages of Berman, Degwekar, Rothblum and Vasudevan below. Then the second outcome is impossible for $\sigma+a=O(\log\lambda)$. Guess $(st,aux)$ uniformly and run $V'$. This accepts a sampled true statement with at least $2^{-(\sigma+a)}$ times the probability in (i), and a sampled false one with probability at most $\varepsilon_g$. At 64 bytes, that argument needs both $\varepsilon_g$ and the advantage in telling the samples apart to be below $2^{-512}$.

### Very short stubs give witness encryption

*Witness encryption* encrypts to a statement, so that any witness decrypts and a false statement hides the message. If stubs are short enough to enumerate, a sender can do this without seeing a leaf, by encrypting to every possible stub.

**Corollary 1 (witness encryption).** Let $M$ depend only on $pp$, and let honest leaves have $\beta\le\beta_0\le q/2.06$. Let $`\mathrm{Adv}_0`$ be the LWE advantage for $M$ at noise $`D_{q/2\beta_0}`$, given $(pp,G)$. To encrypt $b$ to $x$, send $`\mathsf{Enc}_t(M,y,q/2\beta,q/2\beta_0;b)`$ for every $(st,aux)$ whose derived $\beta$ is at most $\beta_0$. Then a holder of a witness errs with probability at most $e^{-t\alpha^2/2}$. An attacker that always picks a false $x$ has an advantage $\delta$ with

```math
\left(\frac{\delta}{t2^{\sigma+a}}\right)^2\le\varepsilon_g+2\mathrm{Adv}_0+e^{-0.26g^2},
```

where $\varepsilon_g$ and $`\mathrm{Adv}_0`$ are taken at the running time of the reduction. If $\sigma+a=O(\log\lambda)$, $t=\lambda$ and the right side is negligible, this is witness encryption for $\mathcal{L}$, with a uniform public string and a random oracle.

*Proof.* The holder of $w$ runs $\mathsf{Leaf}(x,w)$ and decrypts the part for its own $(st,aux)$, in which $r'\le r=q/2\beta$.

For security, run the hybrid argument of Lemma 3(b) over all $t2^{\sigma+a}$ positions. At a position that the sender skips, the two hybrids are equal. There we take a dummy instance, with a fixed $y\ne 0$, $\beta=\beta_0$ and the constant predictor $O_c=I$. Its correlation is $\mathbb{E}\cos\theta(s)=0$, and the extractor measures the zero vector, which never counts as a success. At every position the distribution of $u$ depends only on $M$, so $\mathcal{D}$ is an LWE distinguisher. An extracted vector passes $`\mathsf{Check}_g`$ on a false $x$. ∎

A common $M$ is needed, because the sender encrypts to malformed stubs too. Suppose that one of them derives a block-diagonal $M$ with tiny blocks, for which LWE is easy, and a $y$ with no short preimage. Every other hypothesis still holds, yet anyone can recover $s$ and decrypt that part of our ciphertext. [A script](../../code/recursion/mergeable-hiding-accumulation/fourier_toys.py) builds such a pair.

Short proofs are known to give encryption in other settings. [Berman, Degwekar, Rothblum and Vasudevan](https://eprint.iacr.org/2018/548) build public-key encryption from zero-knowledge arguments for hard languages in which the prover says very little, and [Liu, Mazor and Pass](https://eprint.iacr.org/2024/1932) characterize witness encryption by arguments of a similar kind. [Faonio, Nielsen and Venturi](https://eprint.iacr.org/2015/740) study arguments in which the verifier can predict the prover's answer. These give witness encryption, extractable if they are arguments of knowledge. [Boneh, Ishai, Sahai and Wu](https://eprint.iacr.org/2018/133) get a form of witness encryption from non-interactive arguments with proofs of one bit. [Barta, Ishai, Ostrovsky and Wu](https://eprint.iacr.org/2020/1319) get witness encryption from proofs of one generic group element, and [Garg et al.](https://eprint.iacr.org/2025/1364) from linearly verifiable arguments for particular relations.

### Merging by addition supplies the gap

Suppose that merging adds the vectors $z$. A leaf may be repeated, so the check on $n$ leaves must allow $n$ times the norm of one. But $n$ independent centered vectors typically add up to at most about $\sqrt{n}$ times that norm. A cheater can hide one long vector in the difference, so a sound scheme must already be sound for long vectors.

**Lemma 4 (addition gives the gap).** Let all leaves share $M$, and let $\mathsf{Merge}$ add their vectors $z$ and keep their side bits. Let $\mathsf{Check}$ on $j$ leaves accept if and only if $Mz$ is the sum of the leaves' targets and $|z|\le\beta(j)$, a function of $j$ alone. Suppose that some valid leaf's vector has norm exactly $\beta_1=\beta(1)$, that $`n\beta_1<q/2`$, and that honest vectors have mean zero given $(pp,G)$. Then at $g=n-\sqrt{n}$,

```math
\varepsilon_g(T)\le n\,\varepsilon(T+T_n).
```

Here $\varepsilon$ is the soundness error against quantum adversaries, and $T_n$ is the time to make $n-1$ leaves, merge and seal.

*Proof.* Merging $n$ copies of the leaf of norm $\beta_1$ gives norm $n\beta_1$, without wrapping around modulo $q$. So completeness forces $\beta(n)\ge n\beta_1$.

Let an adversary output a false statement and a leaf whose vector $z$ passes $`\mathsf{Check}_g`$. Let $S$ be the sum of $n-1$ fresh honest vectors. Given $(pp,G)$ they are independent and centered, so $\mathbb{E}|S|^2\le(n-1)\beta_1^2$. By Markov's inequality, $|S|\le\sqrt{n}\beta_1$ with probability at least $1/n$, whatever the adversary did. Then $z+S$ has norm at most $n\beta_1$ and the right image. So the merged object is valid, and seals to an accepted proof with a false statement. ∎

A slightly smaller gap saves the factor $n$. Markov's inequality also gives $|S|\le\sqrt{2n}\beta_1$ with probability above $1/2$, so $\varepsilon_g(T)\le 2\varepsilon(T+T_n)$ at $g=n-\sqrt{2n}$.

## D. Generic labels are incompressible

We turn to schemes that use a homomorphic commitment as a black box. As in the generic group model, an oracle gives each committed vector a random string as its label, and does linear algebra on labels when asked. How many bits must a verifier read to get hold of labels that someone else made?

### The generic module

Let $\mathcal{A}$ be a principal ideal domain in which matrix normal forms can be computed in polynomial time, such as $\mathbb{Z}$, a finite field, or the polynomials over one. Let $\mathbb{K}$ be its field of fractions. Let $F$ be the free $\mathcal{A}$-module on generators $`g_{\nu}`$, one for each bit string $\nu$, which is the generator's *name*. We call the elements of $F$ *points*.

The oracle $\mathrm{GM}(L)$ keeps a partial injection $`\xi:F\to\{0,1\}^L`$, which is empty at first. A string is *valid* if it is in the current image of $\xi$. The query $\mathsf{Gen}(\nu)$ asks for a generator, $\mathsf{Add}$ and $\mathsf{Sub}$ take two strings, and $\mathsf{Mul}$ takes a scalar and a string. If any input strings are invalid, the oracle reports which and does nothing more. Otherwise it returns $\xi$ of the resulting point, drawn uniformly from the unused strings if the point is new.

This idealizes a commitment in two ways. It binds vectors of every norm, where a lattice commitment binds only short ones. And it is *sparse*: no string is valid until the oracle has handed it out. Real labels are *dense*, in that a made-up string is often a valid commitment to something.

### The price of a label

An arbitrary algorithm $\mathcal{P}$ runs first and outputs $B$ bits. Then $V$ runs on these bits and on inputs independent of $\xi$, making $q_V$ queries. Let $Q$ bound the queries of both together. A *base string* is a valid string that $V$ submits without having received it from the oracle. Every other label that $V$ meets is computed from base strings and generators.

A base string can cost somewhat less than $L$ bits. For instance, $\mathcal{P}$ can search for a label that begins with about $\log Q$ zeros, and $V$ can find its last $\log q_V$ bits by trial. The lemma allows a discount of about this size, and puts the price at

```math
L'=L-\log Q-2\log q_V-3.6.
```

**Lemma 5 (incompressibility).** Let $Q^2\le 2^L$ and $L'\ge 1$. The probability that $V$ submits at least $b$ distinct base strings is at most $2^{B+2-bL'}$.

The proof is a compression argument, a technique that [Corrigan-Gibbs and Kogan](https://eprint.iacr.org/2017/1113) use for lower bounds in generic groups. We describe the oracle's random strings by giving the $B$ bits and leaving out the base strings, which a decoder recovers by running $V$. Random strings cannot be compressed, so the $B$ bits must make up for what was left out.

The difficulty is to tell the decoder where in $\mathcal{P}$'s run each of $V$'s strings belongs. From a few base strings, $V$ may compute a great many labels that $\mathcal{P}$ also met, and we cannot afford a pointer for each. But these labels are linearly related. Pointers to a basis are enough, and the decoder can work out the rest.

*Proof.* Fix all randomness, all inputs and $G$. Let $\Xi$ be a uniform list of $Q$ distinct strings, and give the $i$-th new point the $i$-th entry. Each list has probability $`\prod_{i<Q}(2^L-i)^{-1}\le 2^{1-QL}`$, because $`\prod_{i<Q}(1-i2^{-L})\ge 1-Q^2/2^{L+1}\ge 1/2`$. We encode injectively the lists that lead to exactly $j$ base strings.

*Formal vectors.* The decoder does not know the points behind the base strings, so it treats them as $j$ unknowns. Let $W=(F\otimes\mathbb{K})\oplus\mathbb{K}^j$. Let $\mathrm{ev}:W\to F\otimes\mathbb{K}$ be the identity on the first part, and send the $i$-th unit vector to the point of the $i$-th base string.

Call a string *seen* once $V$ has received it or submitted it as a base string. At most $3q_V$ strings are seen, and every valid input of $V$ is either seen or a new base string. We give each seen string $\varsigma$ a vector $f(\varsigma)\in W$ with $`\mathrm{ev}\,f(\varsigma)=\xi^{-1}(\varsigma)`$, and a base string gets its unit vector. We also keep a subspace $\mathrm{Rel}\subseteq\ker\mathrm{ev}$ of the relations that $V$ has found, which is zero at first. A query with valid inputs has a formal result $f\in W$, and there are three cases.

(a) If $f-f(\varsigma)\in\mathrm{Rel}$ for a seen $\varsigma$, the answer must be $\varsigma$, since $F$ embeds in $F\otimes\mathbb{K}$. Nothing is recorded.

(b) If not, but the answer is nevertheless a seen $\varsigma$, we add $f-f(\varsigma)$ to $\mathrm{Rel}$. We record this *relation* by the index of the query and the index of $\varsigma$, for which there are at most $3q_V^2$ choices.

(c) Otherwise the answer is unseen. We write it out in full and give it the vector $f$.

*Pivots.* The space $\mathrm{Rel}$ meets $F\otimes\mathbb{K}$ only in 0. So if the run ends with $\rho$ relations, the quotient $\bar{W}=W/(F\otimes\mathbb{K}+\mathrm{Rel})$ has dimension $j-\rho$. Call a seen string *old* if $\mathcal{P}$ defined its point, and order the old strings by their index in $\Xi$. A *pivot* is an old string whose image in $\bar{W}$ is outside the span of the earlier ones. Base strings are old and span $\bar{W}$, so there are exactly $j-\rho$ pivots. We record each by its index among the seen strings and its index in $\Xi$, for which there are at most $3q_VQ$ choices.

*The code.* A codeword holds the $B$ bits, the $j$ records of relations and pivots, and the $j$ positions, among $V$'s at most $2q_V$ inputs, at which base strings are first submitted. It ends with a stream of strings written in full: the answers of case (c), then the entries of $\Xi$ defined by $\mathcal{P}$ and never seen by $V$, then the unused entries. Every entry other than the base strings is written once, so the stream has $Q-j$ strings.

*Decoding.* First run $V$. An unseen input is valid exactly if its position is listed, and cases (a) to (c) give each answer. This yields the seen strings, their vectors and $\mathrm{Rel}$.

Then run $\mathcal{P}$, simulating the oracle with true points. Suppose that a new point $x$ gets index $i$. If $i$ is the index of a pivot, answer with the recorded string, and note that $\mathrm{ev}$ sends its vector to $x$. Otherwise let $U$ be the span of $F\otimes\mathbb{K}$, $\mathrm{Rel}$ and the vectors of earlier pivots, on which $\mathrm{ev}$ is now known. If a seen $\varsigma$ has $f(\varsigma)\in U$ and $`\mathrm{ev}\,f(\varsigma)=x`$, the answer is $\varsigma$. If none does, then $\xi(x)$ is unseen, because an old string that is not a pivot has its vector in $U$. In that case read it from the stream. The remaining answers of case (c) and the rest of the stream complete $\Xi$.

*Counting.* A record is a relation or a pivot, so it has at most $6q_VQ$ values, and there are at most $2^B(2q_V)^j(6q_VQ)^j2^{L(Q-j)}$ codewords. So exactly $j$ base strings occur with probability at most $2^{B+1}(12q_V^2Q/2^L)^j\le 2^{B+1-jL'}$. Sum over $j\ge b$. ∎

[A small program](../../code/recursion/mergeable-hiding-accumulation/label_encoding.py) implements this encoder and decoder over $\mathbb{Z}$. Black-box groups are known to limit proof systems in other ways too. [Catalano, Fiore, Gennaro and Giunta](https://eprint.iacr.org/2022/696) rule out a large class of concise vector commitments in groups without pairings, and [Giunta](https://eprint.iacr.org/2023/897) a large class of non-interactive zero-knowledge proofs.

## E. Hidden labels and the selection bound

How much must a verifier read per leaf, if hashes and commitments are black boxes? That depends on what it does with the leaves' labels. Suppose that a body holds the labels of a secret $u$ and a mask $u'$, and the vector $u+u'$ in the clear. The leaf's check adds the two labels, and compares the sum with a label that it builds from generators. So the check shows which point the sum stands for, and we call that label *named*. The labels of $u$ and $u'$ stay *hidden*.

If the hidden labels of different leaves are unrelated, Lemma 5 charges about $L'$ bits for each leaf whose hidden labels the verifier uses. That is Theorem 3(a). A verifier that reads much less must judge most leaves by hash values and named labels alone. Theorem 3(b) shows that a few of these are not enough, unless false statements have short refutations.

### The model

All algorithms use $G$ and $\mathrm{GM}(L)$ by classical queries only. The relation $\mathcal{R}$, the statements and $pp$ do not depend on the oracles, and statements and witnesses have fixed lengths. Soundness and hiding hold for every fixed statement, against adversaries with bounded queries and unbounded time. The simulator is efficient on every $x$, true or false. Bounds on time and queries hold for all inputs and oracle answers.

We study the following run on true instances $(x_i,w_i)$, one for each *slot* $i\le n$.

1. Party $P_i$ runs $\mathsf{Leaf}(x_i,w_i)$ with $q_P$ queries, and then $\mathsf{Check}$ on the output with $q_C$ queries. Let $\tau_i$ be the table of the check's queries and answers, and put $q'=q_P+q_C$.
2. A fixed sequence of merges follows, and then $\mathsf{Seal}$.
3. The verifier makes $q_V$ queries. Besides $X$ and $pp$ it reads $B=ns'$ bits, so $s'$ counts the bits per leaf, final proof included.

Let $Q$ bound the run's queries, with $Q^2\le 2^L$ and $L'\ge 1$ as in Lemma 5. Let $T_0$ bound the total time of the run and of $\mathsf{Sim}$.

We *filter* the run by treating a string as invalid for $P_i$ until $P_i$ has itself received it. The order of the parties then does not matter, since $d$ points get given labels with probability $`\prod_{i<d}(2^L-i)^{-1}`$ in any order. The filter has an effect only if some $P_i$ guesses another party's label. Running $P_i$ first shows that this has probability at most $2Q^2/(2^L-Q)$ in total. All errors below refer to the filtered run.

Linear algebra tells us what a table reveals. For a set $\mathcal{T}$ of query records, let $\Phi(\mathcal{T})$ be the $\mathbb{K}$-space spanned by the generators and the valid strings in $\mathcal{T}$, modulo one relation for each answered query. For real records, sending each string to its point defines a map $\mathrm{ev}:\Phi(\mathcal{T})\to F\otimes\mathbb{K}$ that fixes the generators. Dividing out the generators leaves a space $\bar{\Phi}(\mathcal{T})$ of unknowns, which for the check in our example has dimension one. A valid string of $\tau_j$ is *named* if it is 0 in $\bar{\Phi}(\tau_j)$, and *hidden* otherwise.

The *outer run* for slot $j$ is everything other than $P_j$, and $`\mathcal{T}_{-j}`$ holds its records together with $\tau_j$. *Locality* says that outsiders learn nothing about the leaf's queries beyond what its check shows. It is the event $`\mathsf{Loc}_j`$ that three conditions hold.

- (L1) Every input of $G$ that is asked both by leaf $j$ and in the outer run is in $\tau_j$.
- (L2) Every string that leaf $j$ receives, and that is submitted or received in the outer run, is a valid string of $\tau_j$.
- (L3) The map $`\bar{\Phi}(\tau_j)\to\bar{\Phi}(\mathcal{T}_{-j})`$ is injective, so outsiders find no new relation among the hidden strings.

### Hidden labels must be paid for

The verifier *touches* a string if it submits or receives it.

**Theorem 3(a) (touch bound).** For every tuple of true instances and a uniform slot $j$, the probability that $`\mathsf{Loc}_j`$ holds and $V$ touches a hidden string of $\tau_j$ is at most

```math
p=\frac{s'+(\lambda+2)/n}{L'}+2^{-\lambda}.
```

*Proof.* For each slot $j$ with that event, pick a touched hidden string $t_j$. We claim that the $t_j$ are independent in $`\bar{\Phi}(\mathcal{T}_V)`$, where $`\mathcal{T}_V\subseteq\mathcal{T}_{-j}`$ holds the verifier's records. A party $P_i$ submits only what it has received, so its own records express all its strings in generators. For $i\ne j$ these records lie in $`\mathcal{T}_{-j}`$. So a relation $\sum c_it_i=0$ with $c_j\ne 0$ gives $t_j=0$ in $`\bar{\Phi}(\mathcal{T}_{-j})`$. By (L3), $t_j$ would then be named.

The base strings span $`\bar{\Phi}(\mathcal{T}_V)`$, so there are at least as many of them as there are such slots. By Lemma 5 there are fewer than $(B+\lambda+2)/L'$, except with probability $2^{-\lambda}$. Divide by $n$. ∎

It matters that $\tau_j$ comes from the check of the leaf alone. Suppose that it recorded a rehearsal of the outer run instead. Take distinct statements, let each body be the label of $`g_{x_i}`$, and let the verifier submit only the sum of these labels, carried in $\pi$. This one base string would then be hidden for every slot, and the bound would fail.

### A leaf selects, and a simulator programs

Now suppose that the verifier touches no hidden label. In the smallest case there is no public string, a leaf fixes one input $y$, and the verifier looks only at the Fiat–Shamir challenge $a=G(y)$. An honest leaf cannot choose $a$. At most it can *select* a favorite among its queries, so the entropy of $a$ given $y$ falls short of its length by at most $\log q'$ bits. By hiding, nearly the same holds for the simulator on a true statement.

On a false statement, a simulator that still convinces the verifier must have *programmed* $a$, leaving it about $\log(1/\varepsilon)$ bits short or more. Otherwise a cheater could take $y$ from the simulator, ask the real oracle for $a$, and sample the rest of a simulated leaf to match. So if $\log q'$ is well below $\log(1/\varepsilon)$, statistics of the simulator's output tell true statements from false ones. An unbounded prover can certify such statistics to an efficient verifier, and that is the refutation. With $k$ oracle values in place of one, selection is worth at most about $k\log q'$ bits.

[Fortnow](https://doi.org/10.1145/28395.28418), and [Aiello and Håstad](https://doi.org/10.1016/0022-0000%2891%2990006-q), turned a simulator into a cheater in this way to find the limits of statistical zero knowledge. [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) argue that the verifier of a zero-knowledge incremental proof must query a point that the simulator programs. Here we ask how many of a leaf's points it must query.

### Views and selection systems

First we fix the other leaves, so that the scheme can be run around any given $x$. Let $\mathbf{a}$ name a slot and true instances for the other slots. Let $\Gamma((x,w),\mathbf{a})$ be the probability of the event of Theorem 3(a) with $(x,w)$ in that slot. For any distribution on $\mathcal{R}$, drawing all $n$ instances from it and the slot uniformly gives $`\mathbb{E}\,\Gamma\le p`$. So by the minimax theorem, one distribution of $\mathbf{a}$ gives $`\mathbb{E}_{\mathbf{a}}\Gamma\le p`$ for every $(x,w)$.

Fix $\delta_0>0$. By Hoeffding's inequality and a union bound, some list of $O((|x|+|w|)/\delta_0^2)$ values of $\mathbf{a}$, a power of two in number, gives a mean of at most $p+\delta_0$ for every $(x,w)$. We take this list as advice. From now on $P$ is the party that holds $x$, and $\tau$ is its table. The algorithm $\Pi$ draws $\mathbf{a}$ from the list and does the outer run up to $V$, with $`q_{\Pi}`$ queries.

Next we need oracles that continue from $\tau$, even if $\tau$ was simulated. Let $F^{\circ}\subset F$ be spanned by the generators with names no longer than $T_0$, which include all that the run can ask for. Let $N\subset\Phi(\tau)$ be the $\mathcal{A}$-module generated by $F^{\circ}$ and the valid strings of $\tau$. Call $\tau$ *well formed* if its $G$-part is a function, the generators are independent in $\Phi(\tau)$, distinct valid strings have distinct classes, and $N\cap(F\otimes\mathbb{K})=F^{\circ}$. This can be tested with normal forms. Real tables pass, since $\mathrm{ev}$ maps $N$ into $F^{\circ}$ and fixes the generators.

The *simulated oracle* $`S_{\tau}`$ answers $G$ from $\tau$ where it can, and uniformly elsewhere. It runs the module oracle on $N$, starting from the strings of $\tau$. It draws new strings uniformly from $`\{0,1\}^L`$, and aborts on a collision with its table.

A *view* is a pair $v=(z,\varphi)$. The first part is $z=(pp,st,o,\tau)$. The second holds the randomness and oracle answers of $\Pi$ and $V$ when they run under $`S_{\tau}`$, and has distribution $\chi(\varphi\mid z)$. The view has distribution $\mu_v$ if $z$ comes from $P$, and $\nu$ if it comes from $\mathsf{Sim}(x)$. We can sample $\nu$ for every $x$. For true $x$ it is within distance $\zeta$ of $\mu_v$, where $\zeta$ is the hiding error at $q_C$ queries.

The parts of $\tau$ that anyone can compare with the real oracles are its *entries*. An entry $(y,a)$ is an input of $G$ with its value, or the coordinates of a named string with that string. In both cases we call $y$ a point. Let $W(v)$ be the set of entries that $V$ asks or touches, and fix an efficient predicate $\mathsf{E}(v)$, such as $|W(v)|\le k$. A view is *good* if $\tau$ is well formed, $`S_{\tau}`$ does not abort, $\mathsf{E}(v)$ holds, and $V$ accepts, touches no hidden string, and never receives a string that it had submitted while it was invalid.

To measure selection, we compare two ways of listing the entries in $W(v)$. One guesses in advance which of $P$'s queries they will be. The other reads them off the view, and guesses their order. Both produce a *sequence* $(a_0,y_1,a_1,\ldots,y_k,a_k)$, where $a_0=pp$ and unused places hold a stop symbol with an empty answer. A *selection system* counts the two kinds of guess by numbers $\mathrm{Fam}$ and $\mathrm{Ord}$, as follows.

- Each view has a set of *candidate* sequences. For a good view, each candidate lists distinct entries of $\tau$, including all of $W(v)$. For any other view, the only candidate is the sequence of stops. An efficient sampler outputs each candidate with a computable probability $u(\cdot\mid v)\ge 1/\mathrm{Ord}$.
- A *rule* watches $P$, knows all true points, and builds a sequence by *forwarding* at most $k$ points, each before its value is drawn. It may forward a point when $P$ first asks for it, or itself ask $G$ a new input. There are $\mathrm{Fam}$ rules, and for every run of $P$ and every view, one of them must produce a candidate.

In the *basic system*, $\mathsf{E}$ says that $|W(v)|\le k$, the candidates are the orderings of $W(v)$, and a rule is a set of at most $k$ query indices. Some rule produces a candidate, because every entry was first defined while $P$ ran, and coordinates computed from $\tau$ are the true ones. Here $\mathrm{Fam}\le\binom{q'+k}{k}$ and $\mathrm{Ord}\le(1+2^{-19})k!$, where the small excess lets us sample an ordering from a fixed number of bits.

### The selection bound

**Theorem 3(b) (selection bound).** Take a selection system. Let $\gamma$ bound, for every tuple of true instances and every slot $j$, the probability that $V$ rejects or that $`\mathsf{Loc}_j`$ or $\mathsf{E}$ fails. Let $\varepsilon$ be the soundness error at $`\hat{q}=q_{\Pi}+3kq_C+21q_C^2`$ queries, with $(Q+\hat{q})^2\le 2^{L-10}$. Suppose that

```math
\eta=\gamma+\zeta+p+\delta_0+3Q^2/2^L<1.
```

Put $\kappa=\log\frac{1}{1-\eta}$, and let $`0<\delta\le 1`$.

(i) If

```math
(1+\delta)\log(\mathrm{Fam}\cdot\mathrm{Ord})+\log(\mathrm{Ord}/\delta^2)+(3+2\delta)\kappa+8<\log(1/\varepsilon),
```

then the complement of $\mathcal{L}$ at this length has nondeterministic circuits of size $\mathrm{poly}(T_0,2^{\kappa}\mathrm{Ord}/\delta,1/\delta_0)$.

(ii) Let $\mathrm{Ord}=1$ and $1\le k\le 3q_C$. Let $\ell$ be the maximum of 64, the answer lengths and $\log(3q_C+1)$, and suppose that $\zeta(|pp|+k\ell+k\log(3q_C+1))\le 1/2$. If

```math
\log\mathrm{Fam}+3<(1-\eta-\delta)\log(1/\varepsilon),
```

then circuits of size $\mathrm{poly}(T_0,1/\delta,1/\delta_0)$ reduce $\mathcal{L}$ to Entropy Difference.

Entropy Difference asks which of two samplable distributions has more entropy, given that their entropies differ by at least one bit. [Goldreich and Vadhan](https://doi.org/10.1109/ccc.1999.766262) show that it lies in SZK, the class of problems with statistical zero-knowledge proofs.

To read the theorem as a barrier, take the basic system, and a language whose false statements need larger refutations than these, of size beyond a polynomial in $k!$ and $T_0$. At $\eta=2/3$, say, the inequality in (i) holds up to some $k=\Omega(\log(1/\varepsilon)/\log q')$. For that $k$, the terms of $\eta$ must therefore add up to more than $2/3$. If completeness, hiding and locality seldom fail, that leaves only $p\approx s'/L'$ and the failure of $\mathsf{E}$. So for some tuple and slot, the verifier meets more than $k$ of the leaf's entries with probability at least about $2/3-s'/L'$.

This counts entries, even those that anyone could compute from the statement, so it is not yet a bound in bytes. Besides dense labels, the model leaves out rounding, rings with zero divisors, labels inside $x$ or $\mathcal{R}$, and a structured $pp$.

### Proof of the selection bound

We describe the cheater's attempt to imitate the simulator by a distribution $\mathsf{Q}$. It comes fairly close to the simulator's good views if $x$ is true (Steps 1 and 2), and almost never produces one if $x$ is false (Step 3). Steps 4 and 5 detect the difference.

*Step 1: true statements have good views.* Let $x$ be true, and run $P$ first. Fix its transcript, and a real transcript of the outer run in which locality holds. We show by induction on the queries that $`S_{\tau}`$ can produce the latter. The invariant is that each string $\varsigma$ in its table has a formal point $f(\varsigma)\in N$, which $\mathrm{ev}$ sends to the true point, and whose image in $`\Phi(\mathcal{T}_{-j})`$ is the class of $\varsigma$.

By (L1), an input of $G$ is in $\tau$ or was never asked by $P$. By (L2), a submitted string that is really valid is in $\tau$ or was received in the outer run, so the two oracles agree on validity. Now let a query have formal result $f$. If $f$ is the formal point of a string in the table, both oracles return that string.

Otherwise the real answer is new. By (L2) it is not a string of the leaf outside $\tau$. And if it were a string $\varsigma$ of the table, $f-f(\varsigma)$ would be a non-zero vector in the kernel of $\mathrm{ev}$. That vector would be non-zero in $\bar{\Phi}(\tau)$, yet this query would make it zero in $`\bar{\Phi}(\mathcal{T}_{-j})`$, against (L3).

A given new answer has probability at most $(2^L-Q)^{-1}$ in the real run and $2^{-L}$ under $`S_{\tau}`$. So the transcript keeps at least a fraction $1-Q^2/2^L$ of its probability. The last condition of goodness fails under $`S_{\tau}`$ with probability at most $2q_V^2/2^L$. Hence $\mu_v(\text{good})\ge 1-\eta+\zeta$.

*Step 2: selection bounds the divergence.* From here on, distributions are on pairs of a sequence and a view. The one that we can sample is $\mathsf{m}$, which draws the view from $\nu$ and the sequence from $u$. Let $`h_i=(a_0,y_1,\ldots,a_{i-1})`$, so that $`h_{k+1}`$ is the whole sequence, $\mathrm{seq}$.

The cheater's distribution $\mathsf{Q}$ follows $\mathsf{m}$, except that it does not control the answers. It draws $a_0$ uniformly, and then in turn each $y_i$ from $\mathsf{m}(\cdot\mid h_i)$ and $a_i$ uniformly. Last it draws $z$ from $\mathsf{m}(\cdot\mid\mathrm{seq})$ and $\varphi$ from $\chi(\cdot\mid z)$. It aborts if a condition has probability zero. Let $\mathrm{Acc}$ be the event that the view is good and the sequence is a candidate.

For true $x$, let $\mu$ and $\mu_E$ both draw the view from $\mu_v$. In $\mu$ the sequence comes from a uniform rule, chosen in advance. In $\mu_E$ it comes from a rule chosen with hindsight to produce a candidate, so $\mu_E\le\mathrm{Fam}\cdot\mu$. Let $\mu'$ be proportional to $`\min(\mu_v,\nu)(v)\,\mu_E(\mathrm{seq}\mid v)`$ on good views, and zero elsewhere. By Step 1 and hiding, these weights sum to at least $1-\eta$. So

```math
\mu'\le 2^{\kappa}\,\mathrm{Fam}\cdot\mu\qquad\text{and}\qquad\mu'\le 2^{\kappa}\,\mathrm{Ord}\cdot\mathsf{m}.
```

Expand the Kullback–Leibler divergence $\mathrm{KL}(\mu'\Vert\mathsf{Q})$ by the chain rule, in the order of $\mathsf{Q}$'s draws. The terms for the $y_i$ and $z$ are also terms of $\mathrm{KL}(\mu'\Vert\mathsf{m})\le\kappa+\log\mathrm{Ord}$. For the others we compare with $\mu$, under which $\varphi$ has distribution $\chi(\cdot\mid z)$ given $(\mathrm{seq},z)$, and $(h_i,y_i)$ is fixed before $a_i$ is drawn. There $a_i$ is uniform if it comes from $G$, and takes each value with probability at most $(2^L-Q)^{-1}$ if it is a label. So the terms for the $a_i$ and $\varphi$ exceed terms of $\mathrm{KL}(\mu'\Vert\mu)\le\kappa+\log\mathrm{Fam}$ by at most $`1.5Q^2/2^L<0.002`$ in all. Since every term is non-negative,

```math
\mathrm{KL}(\mu'\Vert\mathsf{Q})\le\Delta+0.002,\qquad\text{where}\quad\Delta=\log(\mathrm{Fam}\cdot\mathrm{Ord})+2\kappa.
```

*Step 3: the cheater.* We show that $\mathsf{Q}(\mathrm{Acc})\le\varepsilon'=\varepsilon/(1-2^{-8})$ for false $x$, by following $\mathsf{Q}$ with the real oracles. The cheater takes $a_0=pp$. It gets each $a_i$ from $G$, or computes $\xi(y_i)$ from at most $q_C$ generators in $3q_C$ queries. It draws $z$, and stops unless $\tau$ is well formed.

The merges may use strings of $\tau$ that are not real labels, so the cheater gives them stand-ins, built on generators that nobody else can ask for. The module $N/F^{\circ}$ is torsion-free and generated by at most $2q_C$ strings. So $N=F^{\circ}\oplus H$ with $H$ free, and we can choose $H$ inside the span of $\tau$'s generators and strings. Mapping a basis of $H$ to generators with names longer than $T_0$ gives an injection $\iota:N\to F$ that fixes $F^{\circ}$. The *shadow* of a string $\varsigma$ of $\tau$ is $\xi(\iota f(\varsigma))$. There are at most $3q_C$ strings, each with at most $3q_C$ coordinates, so all the shadows take at most $3q_C+18q_C^2$ queries.

The cheater runs $\Pi$ under $`S_{\tau}`$ and outputs the result. It takes each new answer from $G$, or from one real query on the shadows of the inputs, so that a new string is its own shadow.

Fix an outcome $\varpi\in\mathrm{Acc}$, which contains at most $3Q$ strings. Call a point *visible* if it is some $y_i$, or the image under $\iota$ of a point that is new in the outer run. Visible points are distinct, and their labels in $\varpi$ are distinct. The other points that the cheater defines are *auxiliary*, and are determined by $\varpi$. Consider the event that all randomness, all values of $G$ and all visible labels are as in $\varpi$, and that auxiliary labels avoid the strings of $\varpi$. Each visible label is then unused when it is drawn, and so has probability at least $2^{-L}$. The event has probability at least $\mathsf{Q}(\varpi)(1-3Q\hat{q}/(2^L-Q-\hat{q}))\ge\mathsf{Q}(\varpi)(1-2^{-8})$.

On this event the real verifier sees $\varpi$. It touches no hidden string, and the entries that it meets are in the sequence, so their real values are those of $\tau$. The strings of the outer run are the real labels of their images under $\iota$. A string that is invalid under $`S_{\tau}`$ is not an auxiliary label. Nor is it the label of a visible point that the cheater defined early, as an intermediate step, since $V$ would then receive it later. So $V$ accepts, and summing over $\varpi$ gives the claim.

*Step 4: proof of (i).* The statistic that we test is the likelihood ratio $\varrho=\mathsf{m}/\mathsf{Q}$. Put

```math
\vartheta=(1+\delta)(\Delta+0.54)+\log\frac{2(1+\delta)}{\delta},\qquad m_1=\frac{2^{-\kappa}\delta}{2(1+\delta)\mathrm{Ord}}.
```

For true $x$, consider $Y=\log(\mu'/\mathsf{Q})$ under $\mu'$. Since $t\log(1/t)\le 0.531$, its negative part has mean at most 0.531, so by Step 2 its positive part has mean below $\Delta+0.54$. By Markov's inequality, $Y\le(1+\delta)(\Delta+0.54)$ with probability at least $\delta/(1+\delta)$, while $\mathsf{m}/\mu'>2(1+\delta)/\delta$ with at most half that probability. So $\mathsf{m}[\mathrm{Acc},\varrho\le 2^{\vartheta}]\ge m_1$.

For false $x$, Step 3 gives $\mathsf{m}[\mathrm{Acc},\varrho\le 2^{\vartheta+1}]\le 2^{\vartheta+1}\varepsilon'$. By the hypothesis of (i) this is at most $m_1/3$, because the constants sum to at most $`1.08+4+1+\log 3+0.006<8`$.

It remains for an unbounded Merlin to convince an efficient Arthur of the values of $\varrho$ on samples. In the ratio $\chi$ cancels, leaving

```math
\varrho=u(\mathrm{seq}\mid v)\;2^{\sum_i|a_i|}\;\frac{\nu(z)\prod_{i=1}^{k+1}\mathsf{m}(h_i)}{\mathsf{m}(z,\mathrm{seq})\prod_{i=1}^k\mathsf{m}(h_i,y_i)}.
```

Let the sampler of $\mathsf{m}$ use a seed $r$ of $\rho$ bits. The fraction contains $J=2k+3$ probabilities, each of some part of the sampler's output. The $j$-th is $2^{-\rho}N_j(r)$, where $N_j(r)$ counts the seeds that agree with $r$ on that part. So $\mathbb{E}\log N_j=\rho-H_j$, where $H_j$ is that part's entropy. Merlin can prove that a count is large, but not that it is small. So Arthur also checks the average, which leaves no room to understate many counts. Put $\beta=m_1/(160J)$.

1. Merlin claims entropies $`\tilde{H}_j`$, and proves $`H_j\ge\tilde{H}_j-\beta`$. On $O(1/\beta)$ copies this is Entropy Approximation, which is in AM ([Goldreich, Sahai and Vadhan](https://doi.org/10.1007/3-540-48405-1_30)).
2. Arthur sends $\mathrm{poly}(\rho/\beta)$ uniform seeds. For each, Merlin claims counts $`\tilde{N}_j`$, and proves $`\log N_j\ge\log\tilde{N}_j-\beta`$ by the set lower bound protocol of [Goldwasser and Sipser](https://doi.org/10.1145/12130.12137).
3. Arthur checks that the sample mean of each $`\log\tilde{N}_j`$ is at least $`\rho-\tilde{H}_j-\beta`$. Arthur then accepts if and only if fewer than a fraction $2m_1/3$ of the samples are in $\mathrm{Acc}$ with a claimed $\log\varrho\le\vartheta+1/2$.

Choose the repetitions so that, except with probability 0.1, every subprotocol decides correctly, the sample means of $\log N_j$ are within $\beta/2$ of their expectations, and sample fractions are within $m_1/10$ of theirs. For false $x$, Merlin claims the true counts, and entropies at most $\beta/2$ too low. The checks pass, and the fraction is at most $m_1/3+m_1/10$, so Arthur accepts.

For true $x$, suppose that the checks pass. Then the numbers $`\log N_j+\beta-\log\tilde{N}_j`$ are non-negative, with sample mean at most $4\beta$. Their sum over $j$ exceeds $1/4$ on at most a fraction $16J\beta=m_1/10$ of the samples. On the rest, the claimed $\log\varrho$ is right to within $1/4+J\beta\le 1/2$. So the fraction is at least $0.8m_1$, and Arthur rejects. The protocol is public-coin with constantly many rounds, so it collapses to AM ([Babai and Moran](https://doi.org/10.1016/0022-0000%2888%2990028-1)), and fixing Arthur's randomness gives the circuits.

*Step 5: proof of (ii).* Now the sequence is a function of the view, and we test the mean of $\log\varrho$. For a distribution of views, let $d_i=\mathbb{E}|a_i|-H(a_i\mid h_i,y_i)$ be the entropy that the $i$-th answer lacks, with $d_0=|pp|-H(a_0)$. Put $\Psi=\sum_id_i+H(\mathrm{seq}\mid z)$. The formula for $\varrho$ gives $\mathrm{KL}(\mathsf{m}\Vert\mathsf{Q})=\Psi(\nu)$.

Let $x$ be true. In $\mathrm{KL}(\mu_E\Vert\mu)\le\log\mathrm{Fam}$, the terms for the $a_i$ sum to at least $\sum d_i-0.002$, and the term for $\varphi$ is $I(\varphi;\mathrm{seq}\mid z)=H(\mathrm{seq}\mid z)$. So $\Psi(\mu_v)\le\log\mathrm{Fam}+0.002$.

To pass to $\nu$, write $\mu_v=(1-\zeta)\nu_0+\zeta\nu_1$ and $\nu=(1-\zeta)\nu_0+\zeta\nu_2$. A conditional entropy of such a mixture lies between the mixture of the entropies and that plus the binary entropy $h(\zeta)$. So each of the $k+2$ terms of $\Psi$ grows by at most $h(\zeta)$ plus $\zeta$ times its range, which is $|pp|$, $\ell$ or $k\log(3q_C+1)$. Put $\Lambda=\ell+\log(3q_C+1)\ge\max(64,2\log k)$. Then $\zeta\le 1/(2k\Lambda)$, and $`(k+2)h(\zeta)\le 1.5\log(2ek\Lambda)/\Lambda<0.95`$. So for true $x$ we have $`\Psi(\nu)<\log\mathrm{Fam}+1.46`$, and also $\nu(\text{good})\ge 1-\eta$.

For false $x$ with $\nu(\text{good})\ge 1-\eta-\delta$, data processing on the event $\mathrm{Acc}$ gives $\Psi(\nu)\ge(1-\eta-\delta)\log(1/\varepsilon')-1>\log\mathrm{Fam}+1.99$.

If we pad each answer with uniform bits to length $\ell$, then $\Psi$ is a constant plus the difference of the entropies of two samplable product distributions. A constant number of copies and some uniform bits turn this into an instance of Entropy Difference. The reduction estimates $\nu(\text{good})$. It outputs a fixed no-instance if the estimate is below $1-\eta-\delta/2$, and this instance otherwise. Its randomness is fixed as advice. ∎

### Schemes that use only a hash

Without the module we can drop locality, at a price in queries. By rehearsing the outer run many times, a party finds out which of its queries outsiders are likely to repeat.

**Corollary 2 (no module, no locality).** For a scheme without the module, fix any true instances for the other slots. In $P$, replace $\mathsf{Check}$ by $I-1$ private runs of $\Pi$ and $V$, with $I$ uniform in $`\{1,\ldots,N_0\}`$, and put $`q_C=N_0(q_{\Pi}+q_V)`$. Then Theorem 3(b) holds with $\eta=\gamma+\zeta+q_P/N_0$, $`\hat{q}=q_{\Pi}+k`$ and $N_0T_0$ in place of $T_0$, where $\gamma$ covers only rejection and the failure of $\mathsf{E}$. The fixed instances are the advice, and the circuit sizes have no $1/\delta_0$.

*Proof.* Only (L1) is needed. Take $N_0$ runs with independent randomness under the real $G$, and let the $I$-th be the outer run. At most $q_P$ of them repeat a query of the leaf that no earlier run asked, and $I$ is independent of them. ∎

To get from entries to bytes, we must allow for a verifier that derives many inputs of $G$ from one, as in a hash chain. So we count only the inputs from which the others are derived, and charge each for its entropy. A scheme has $c$ *roots* per leaf if the following hold.

- The leaf's data $z$ determine $c$ inputs of $G$, the roots. Each names its statement and its index, and the statements of a run are distinct.
- An efficient public procedure lists further inputs from $(pp,x)$ alone, and from each single root. It never lists a root, and asks $G$ only at that root and at the inputs that it lists.
- The roots and listed inputs are all in $\tau$, and number at most $k$.
- $\mathsf{Leaf}$ asks each root before any input listed from it, except those also listed from $(pp,x)$ or from an earlier root.

Let $\mathsf{E}$ say that the view meets the third condition, that $V$ asks every root, and that $W(v)$ lies among the roots and listed inputs. We again count the failure of locality in $\gamma$.

**Corollary 3 (bytes per root).** Take a scheme without the module that has $c$ roots per leaf.

(a) Theorem 3(b) holds with $p=\delta_0=0$, $`\hat{q}=q_{\Pi}+k`$, $\mathrm{Fam}=\binom{q_P}{c}+1$ and $\mathrm{Ord}\le(1+2^{-19})c!$, and without $1/\delta_0$ in the circuit sizes. If $\mathsf{Leaf}$ asks the roots in the order of their indices, then $\mathrm{Ord}=1$.

(b) Suppose that, given $(G,pp)$, no $c$-tuple is a leaf's tuple of roots with probability above $2^{-cb}$. If with probability $\gamma'$ there are $n'$ leaves all of whose roots $V$ asks, then

```math
s'\ge\frac{n'c}{n}\left(b-\log\frac{eq_V}{n'c}\right)-\frac{\log(1/\gamma')}{n}.
```

If $\mathsf{E}$ fails with probability at most $`\gamma<1/2`$ in each slot, this holds with $n'=n-\lfloor 2\gamma n\rfloor$ and $\gamma'=1/2$.

*Proof.* (a) One rule forwards nothing, and each of the others is a set of $c$ query indices. Such a rule first forwards the inputs listed from $(pp,x)$. At each of its indices it forwards the query if it is new, then runs the procedure and forwards the new listed inputs in order, stopping after $k$ in all. A candidate is fixed by the order of the roots. The other slots hold fixed instances, whose statements the circuits know to be true.

(b) Fix $G$, $pp$ and the verifier's randomness. Each string of $B$ bits then fixes a list of $q_V$ queries. A root names its statement and index, so a set of $n'c$ of these queries fixes at most one choice of $n'$ leaves with one tuple for each. The leaves are independent, so $\gamma'\le 2^B\binom{q_V}{n'c}2^{-n'cb}\le 2^B(eq_V/n'c)^{n'c}2^{-n'cb}$. For the last claim, $V$ misses a root of at most $\gamma n$ leaves on average. By Markov's inequality, it does so for more than $\lfloor 2\gamma n\rfloor$ leaves with probability below $1/2$. ∎

So if the errors are small and the language has no short refutations, (a) forces several roots per leaf, and (b) charges for each. The entropy $b$ is an assumption about the scheme, which we do not derive from hiding.

## F. What a forgetting node must keep

If a node's output is shorter than its inputs' labels together, what is left to vouch for the inputs? In the generic module we already have an answer, because the node's check is itself a verifier.

**Corollary 4 (generic module).** Take for $V$ the deterministic $\mathsf{Check}$ of a merged object, with $n\sigma'$ bits of on-chain data and a body of $\Omega$ bits. Then Theorem 3 holds with $s'=\sigma'+\Omega/n$. If completeness is perfect even for adversarial objects, $\varepsilon$ is the scheme's soundness error at $\hat{q}$ queries plus those of $\mathsf{Check}$ and $\mathsf{Seal}$.

*Proof.* Theorem 3 uses only the number of bits that $V$ reads and its soundness. An adversary that passes $\mathsf{Check}$ on a false statement can run it, seal, and be accepted. ∎

So suppose that, for a uniform leaf, locality holds and the check of a merged object touches one of the leaf's hidden strings with probability $p$. Then the object holds at least $(p-2^{-\lambda})L'-(\lambda+2)/n$ bits per leaf, body included.

### Certificates without a challenge

A lattice scheme might instead follow Waters and Wu, and commit to all $n$ leaves' values $w_i$ on a circuit wire with one label, $\sum_iw_ia_i$. The setup secretly singles out a slot $j$, and a trapdoor decodes $w_j$ from the label, provided that the label commits to something short. To show that it does, each $a_i$ could come with a public *certificate* $z_i$, a short vector that a public linear map sends to a linear encoding of $a_i$. The node would then publish $\sum_iw_iz_i$ as the certificate of its label. The hope is that a certificate needs far fewer than $n$ entries.

But then the $z_i$ satisfy linear relations, and relations give the secret slot away. Suppose that $z_1+z_2=z_3$, and so $a_1+a_2=a_3$. A decoder for slot 1 would read this as $1+0=0$, and decoders for slots 2 and 3 fail to add up in the same way. So everyone knows that the secret slot is none of these three.

Formally, let $p_0$ be prime and $\Vert\cdot\Vert$ any norm on $\mathbb{R}^m$. In *mode* $j\le n$, the setup outputs labels $`a_1,\ldots,a_n\in\mathbb{Z}_q^l`$ and public vectors $z_i\in\mathbb{Z}^m$ with $\Vert z_i\Vert\le\beta$. It also outputs linear maps $M$ and $\Phi$ modulo $q$, with $\Phi$ injective and $Mz_i=\Phi a_i$. Efficient tests tell two modes apart with advantage at most $\mathrm{adv}$.

A label $a$ is *certified* if $Mz=\Phi a$ for some integer vector $z$ with $\Vert z\Vert\le g\beta$. Each setup has a map $\mathsf{Dec}$ from certified labels to $`\mathbb{F}_{p_0}`$, which in mode $j$ *reads the slot* if $\mathsf{Dec}(a_i)=[i=j]$ for all $i$. A *violation* is a pair of labels with $a$, $a'$ and $a+a'$ all certified and $\mathsf{Dec}(a+a')\ne\mathsf{Dec}(a)+\mathsf{Dec}(a')$.

**Theorem 4 (linear certificates are long).** (a) Let $g\ge m$. Suppose that in each mode, except with probability $\delta$, the map $\mathsf{Dec}$ reads the slot and has no violation. Then $m\ge n(1-\delta-\mathrm{adv})$.

(b) Let $g\ge 2m$. Suppose that in each mode $\mathsf{Dec}$ reads the slot except with probability $\delta$, and that efficient algorithms find a violation, with its certificates, with probability at most $\delta'$. Then $m\ge n(1-\delta-S\delta'-\mathrm{adv})$, where $S$ is polynomial in the length of the setup's output.

*Proof.* Let $`\Lambda=\{u\in\mathbb{Z}^n:\sum u_iz_i=0\}`$ be the lattice of relations. The quotient $\mathbb{Z}^n/\Lambda$ embeds in $\mathbb{Z}^m$. So $\Lambda$ is a direct summand of rank at least $n-m$, and its reduction modulo $p_0$ has the same dimension. Let $J$ be the set of coordinates on which this reduction vanishes. Then $|J|\le m$, and anyone can compute $J$ from a basis of $\Lambda$.

We show that in mode $j$ we have $j\in J$, except with probability $\delta''$, which is $\delta$ in (a) and $\delta+S\delta'$ in (b). Then in mode 1 every $j$ is in $J$ with probability at least $1-\delta''-\mathrm{adv}$, and summing over $j$ gives the bound.

(a) With no violation, $\mathsf{Dec}(0)=0$ and $\mathsf{Dec}(-a)=-\mathsf{Dec}(a)$. Write a relation $u\in\Lambda$ as a sum with $|u_i|$ copies of $\pm z_i$. By the Steinitz lemma, with the constant that [Grinberg and Sevastyanov](https://doi.org/10.1007/bf01086559) prove for any norm, these can be ordered so that every partial sum has norm at most $m\beta$. So all the partial sums of labels are certified. The total label is 0, since $\Phi$ is injective, and additivity gives $u_j=0\bmod p_0$.

(b) That sum may be exponentially long, so we need a shorter path. Choose among the $z_i$ a basis $`b_1,\ldots,b_{\rho}`$ of their real span, $\rho\le m$, in which every $z_i$ has coordinates of absolute value at most 1.5. Swapping in a vector with a larger coordinate multiplies the Gram determinant, an integer, by more than 2.25, so polynomially many swaps find such a basis.

For each $u$ in a basis of $\Lambda$ of polynomial bit length, compute $\sum u_iz_i$ by doubling and adding, and carry the label along. After each doubling or addition of some $\pm z_i$, add vectors $\pm b_k$ one at a time until all coordinates are in $[-1/2,1/2]$. Coordinates never exceed 2 in absolute value, so norms never exceed $2m\beta$, and every label met is certified. We end at $0-\sum n_kb_k$, where the $n_k$ are integers of absolute value at most $1/2$. So the corrections cancel, and the last label is 0.

Let $S$ count the additions, including $0+0$ and each $a_i+(-a_i)$. If none is a violation, then $u_j=0\bmod p_0$ as before. An algorithm can output one of them at random, so some addition is a violation with probability at most $S\delta'$. ∎

The condition on $g$ is mild, because $\beta$ is the bound for one leaf. If repeated leaves force $g\ge n$, then either $m>n$ already or $g\ge m$. If only $g\ge\sqrt{n}$, part (a) gives $m\ge\min(\sqrt{n},n(1-\delta-\mathrm{adv}))$.

### Challenges that the verifier cannot repeat

A node might also hash its inputs' bodies to get a challenge, fold them with it, and forget them. The verifier can confirm this challenge only by repeating the query, and to find an unpredictable query it must be told about as many bits as the query has entropy. If nodes keep fewer, it can repeat such queries at only a fraction of the nodes. At the others, the prover could have made up the answers, much as the adversary of Hall-Andersen and Nielsen does for a stretch of an incremental proof. Theorem 5 turns the scheme into an interactive protocol in which the prover does so openly.

All algorithms use $G$ classically, as a black box. A run makes $n'$ nodes with independent randomness, each from $a$ sampled true instances, by $\mathsf{Leaf}$, $\mathsf{Merge}$ and a deterministic $\mathsf{Check}$. Let $T_v$ be the table of all their queries for node $v$. The node has a stub of $\nu$ bits, a body, and public data $`\mathrm{pub}_v=(pp,v,X_v,\text{leaf stubs},\text{shape})`$. An algorithm $\Pi$ does the upper merges and seals. Then $V$ makes $q_V$ queries, and rejects with probability at most $\gamma$. Here $|\pi|$ counts everything that $V$ reads besides these nodes' stubs and public data, including the stubs of upper nodes.

We assume that each query of a node can either be derived from its public data or is unpredictable.

- (D1) The leaf stubs split into $t$ parts. In round $i$, an efficient algorithm $\mathsf{Derive}^G$ lists inputs of $G$, computed from $(pp,v,X_v,\text{shape})$, the first $i$ parts and the values at inputs already listed. The node's work can be scheduled so that it asks no input of round $i$ before those parts are fixed. Let $`\mathrm{Der}_v`$ be the set listed.
- (D2) Given $G$ and $`\mathrm{pub}_v`$, any input outside $`\mathrm{Der}_v`$ is in $T_v$ with probability at most $2^{-b}$.
- (D3) $\Pi$ asks an input in $`T_v\setminus\mathrm{Der}_v`$ only if $\mathsf{Check}$ asks it on node $v$.

In the protocol, a prover with no oracle plays one node. Its verifier $V_2$ keeps a private random function $H$, sampled lazily.

1. $V_2$ sends $pp$ and a uniform slot $v$.
2. In each round $i\le t$, the prover sends part $i$ of the leaf stubs, with $X_v$ in round 1. It gets back the values of $H$ at the listed inputs.
3. The prover sends the node's stub and body, and a table $Z$ of answers of its own choice, at inputs outside $`\mathrm{Der}_v`$. Let $H[Z]$ answer from $Z$ where it can, and from $H$ elsewhere.
4. Under $H[Z]$, the verifier $V_2$ makes the other nodes, with $Q$ queries, and runs $\Pi$ and $V$. It accepts if and only if $V$ accepts without asking an input in $Z$.

The honest prover runs the node, answering unlisted queries at random, and sends as $Z$ the part of $\mathsf{Check}$'s table outside $`\mathrm{Der}_v`$.

**Theorem 5 (prover-chosen challenges).** Assume (D1) to (D3). Let $`0<p<1`$, with $pn'$ an integer, satisfy

```math
p\left(b-\log q_V-\log\frac{e}{p}\right)\ge\nu+\frac{|\pi|+\lambda}{n'}.
```

A prover of time $T$ makes $V_2$ accept an $X_v$ that contains a false statement with probability at most $\varepsilon$, the scheme's soundness error against adversaries whose time is $T$ plus the running time of $V_2$. The honest prover on sampled instances is accepted with probability at least $1-\gamma-p-2^{-\lambda}-Q2^{-b}$.

*Proof.* For soundness, an adversary plays $V_2$ with $H=G$, and outputs the result of $\Pi$. If $V$ accepts under $G[Z]$ without asking an input in $Z$, then with the same randomness it accepts under $G$.

For completeness, (D1) says that an input that is unlisted when the node first asks it is never listed. So the prover's table $T_v$ agrees with $H$ on $`\mathrm{Der}_v`$, and each value was uniform when first used. Hence the node and $G'=H[T_v]$ have the real joint distribution, although $H[Z]$ need not be uniform. Run the rest under $G'$, so that $V$ accepts with probability at least $1-\gamma$. Say that an algorithm *hits* node $v$ if it asks an input in $`T_v\setminus\mathrm{Der}_v`$. If neither $V$ nor another node hits $v$, then by (D3) the run under $H[Z]$ is identical, and $V_2$ accepts.

Given $`(G',\mathrm{pub}_v)`$, the other nodes are independent of $T_v$, so by (D2) they hit $v$ with probability at most $Q2^{-b}$. Given $G'$, all the public data and the verifier's randomness, the nodes' tables are independent, and each of the $2^{n'\nu+|\pi|}$ values of the verifier's remaining input fixes its queries. So $V$ hits $pn'$ or more nodes with probability at most

```math
2^{n'\nu+|\pi|}\binom{n'}{pn'}(q_V2^{-b})^{pn'}\le 2^{n'\nu+|\pi|}\left(\frac{eq_V}{p2^b}\right)^{pn'}\le 2^{-\lambda}.
```

The slot $v$ is uniform and independent of this real run, so $V$ hits it with probability at most $p+2^{-\lambda}$. ∎

Theorem 5 is not a lower bound on $\nu$. No hypothesis mentions the size of a body, and a merge that just concatenates bodies has such a protocol with $\nu=0$. So the protocol need not be a succinct batch argument. It is also still interactive, with $2t+1$ messages after the slot, since challenges hashed from the statements, leaf stubs and shape lie in $`\mathrm{Der}_v`$ and stay with the verifier. Must a forgetting node keep $\lambda$ bits? Does it need a challenge at all? Both questions are open.

## G. A possible way around Theorem 4

Theorem 4 bounds certificates that a wire's label commits to something short. But a scheme might not need them. If a circuit's quadratic identities hold up to *errors* whose coefficients are short multiples of a fixed prime, then for a suitable modulus the circuit is satisfiable, however large the wire values are.

For example, $u=18$ satisfies $u^2-u=3$ modulo 101. It does not look like a bit. But 35 is a square root of 13 modulo 101, so 18 is the reduction of a small algebraic integer, $(1+\sqrt{13})/2$. For a large enough modulus, an identity with small coefficients among a few such numbers can hold only if it holds exactly. We can then reduce it modulo 3 instead, where errors that are multiples of 3 vanish and $u^2=u$ makes every wire a bit.

Let $R$ be the ring of integers of a number field $K$ of degree $d$, and let $\Vert\cdot\Vert$ be the largest absolute value over complex embeddings. Let $q$ be an odd prime for which $R_q=R/qR$ is a field, and $p_0\ne q$ a prime. A circuit has AND gates, NOT gates and constant gates, which fix a wire to a bit. Each wire $i$ carries an arbitrary $u_i\in R_q$.

**Lemma 6 (short errors suffice).** Suppose that the following identities hold modulo $q$. Each has its own error coefficients, written $f$, all in $p_0R$ and with $\Vert f\Vert\le B$.

- For each wire, $`u_i^2-u_i=f_i+f'_iu_i`$.
- For each AND gate, $u_c-u_au_b=f_0+f_1u_a+f_2u_b+f_3u_c$.
- For each NOT gate, $u_c+u_a-1=f_0+f_1u_a+f_3u_c$.
- For each constant gate, $u_i-\mathrm{bit}=f_0$.

If $q>(2B+3)^{16}$, the circuit has a satisfying assignment. One can be computed from the $u$ and $f$ by square tests in $R$, Hensel lifting and linear algebra over $`\mathbb{F}_2`$.

*Proof.* We first lift all the wires at once. The ring $`O=R[X_i]/(X_i^2-(1+f'_i)X_i-f_i)`$, with one variable for each wire, is finite and free over $R$. The map $X_i\mapsto u_i$ sends it onto $R_q$, with prime kernel. Take a minimal prime $\mathfrak{P}$ inside this kernel. It consists of zero divisors, so it meets $R$ in 0, and $O/\mathfrak{P}$ is a domain generated over $R$ by algebraic integers $v_i$. From $|v|^2\le(1+B)|v|+B$ we get $\Vert v_i\Vert\le B+2$.

A gate's *defect* $\Delta$ is the left side of its identity minus the right, at the $v_i$. It has $\Vert\Delta\Vert\le 4B^2+12B+6\le(2B+3)^2$. It lies in the order $O'=R[v_a,v_b,v_c]$, of degree at most $8d$, and in the kernel of $O'\to R_q$, which has index $q^d$. If $\Delta\ne 0$, then $q^d\le[O':\Delta O']=|N(\Delta)|\le(2B+3)^{16d}$, which is false. So the identities hold exactly. Modulo a prime of $O/\mathfrak{P}$ over $p_0$, every $f$ vanishes, and the $v_i$ become bits that satisfy all the gates.

To compute an assignment, we choose a root of each quadratic, consistently across the gates. Fix a prime $\mathfrak{p}$ of $R$ over $p_0$. By Hensel's lemma, each quadratic has roots $r_i(0)$ and $r_i(1)$ in the completion at $\mathfrak{p}$, congruent to 0 and 1. The units $`\delta_i(b)=2r_i(b)-1-f'_i`$ are the two square roots of the discriminant $`D_i=(1+f'_i)^2+4f_i`$, and $\Vert D_i\Vert\le(B+3)^2$. An embedding of $O/\mathfrak{P}$ in the completion gives $v_i=r_i(b_i^{\ast})$ for some bits $b_i^{\ast}$.

Take any set $T$ of one gate's wires with $\prod_TD_i=\rho^2$ for some $\rho\in R$. Since $`0<\Vert\rho\Vert\le(B+3)^3<q`$, we have $2\rho\ne 0$ in $R_q$, so exactly one sign of $\rho$ has $`\prod_T(2u_i-1-f'_i)=\rho`$ in $R_q$. With that sign, $\prod_T\delta_i(b_i)=\rho$ is an affine equation over $`\mathbb{F}_2`$ in the bits $b_i$, and $b^{\ast}$ solves it. By Kummer theory, the sign changes that fix all such products for a gate form the Galois group of $K(\sqrt{D_a},\sqrt{D_b},\sqrt{D_c})$ over $K$. So for any solution $b$ of all the equations, each gate's roots are conjugate to its $v_i$, and its defect is 0. Reduction modulo $\mathfrak{p}$ shows that $b$ satisfies the gate. ∎

The lemma fails without the hypothesis that $R_q$ is a field. If $q$ splits into $d$ primes, a cheater can fail a different gate modulo each. Take a chain of $d$ gates $`u_i=u_{i-1}^2`$ from the constant 0 to the constant 1, which is unsatisfiable, and let $u_i$ be 1 modulo the first $i$ primes and 0 modulo the rest. Then $`u_i-u_{i-1}^2=f\cdot(u_i-u_{i-1})`$ for any $f\in p_0R$ that is 1 modulo the $i$-th prime. For fixed $R$ and $p_0$ there is such an $f$ of size $O(q^{1/d})$, so the lemma's bound is met once $d>16$ and $q$ is large.

So the lemma does not cover the usual power-of-two cyclotomic rings, in which $R_q$ is never a field for $d\ge 4$. The modulus is also large: errors of 20 bits in every embedding ($B=2^{20}$) need $\log q>336$. Whether identities of this kind can be certified succinctly is open.

## H. The barriers at concrete sizes

We evaluate the barriers with [a script](../../code/recursion/mergeable-hiding-accumulation/barrier_values.py) ([output](../../code/recursion/mergeable-hiding-accumulation/barrier_values.out)) to measure how close they come to the target, taking $\lambda=128$ except where stated. The query counts and the entropy $b$ are chosen for illustration. [The script's folder](../../code/recursion/mergeable-hiding-accumulation/README.md) also contains the small checks of Theorem 1 and Lemma 5.

### The gap in Theorem 1

Take $r=r'=q/2\beta$, $2y\ne 0$ and correlation $\epsilon=2^{-\lambda}$. With $\mathrm{Adv}\le 2^{-2\lambda-2}$ and a tail of $2^{-2\lambda-1}$, the extractor succeeds with probability at least $2^{-2\lambda-1}$, at the gap

```math
\frac{K}{\beta}=\sqrt{\frac{(2\lambda+1)\ln 2}{2\pi(1/4-0.883\beta^2/q^2)}}.
```

For $q\ge 100\beta$ this is 10.65, or 15.05 at $\lambda=256$. So correlation $2^{-128}$ is excluded if a solution within the gap can be found only with probability below $2^{-257}$. Merging by addition supplies a far wider gap, 4,032 at $n=4{,}096$ (Lemma 4).

Theorem 2, though, gives an argument only if the completeness in (i) exceeds $\varepsilon_g$. At completeness $2^{-257}$, Lemma 4 then asks for a scheme with soundness error below $2^{-269}$, or $2^{-258}$ at the gap 4,005, against more than twice the attacker's time. At $\varepsilon_g=2^{-128}$ and $t=16{,}425$, the theorem says something only about attackers with $\delta>t2^{-64}\approx 2^{-50}$.

The $t=16{,}425$ ciphertexts per bit of Section B come to about 2.1 million for a 128-bit key. With the best possible coding, a holder that uses only $\langle c,z\rangle$ would still need about 8,200 for the whole key, since at $|z|=\beta$ each carries 0.0157 bits (treating the noise as continuous). An attacker with advantage $2^{-128}$ on one encrypted bit gives a predictor with correlation $2^{-128}/t\approx 2^{-142}$. The same calculation then asks for a gap of 11.2, and an LWE advantage below about $2^{-286}$ in place of $2^{-258}$.

These advantages are smaller than [our yardsticks](../../conventions.md#block-sizes) vouch for. Read the quantum core-SVP cost as a bound $T/2^{0.265\cdot\mathrm{block}}$ on the advantage at time $T$. Even before $T$ is counted, this reaches $2^{-258}$ only from block size 974 on, and $2^{-286}$ from 1,080. ML-DSA-87 has 863. The advantages also ask something of SIS. Given a nonzero $w$ with $Mw=0$ and $|w|\le g'\beta$, output $\pm 1$ with mean $\cos(2\pi\langle w,u\rangle/q)$. By Lemma 1 this distinguishes with advantage at least $\frac{1}{2}e^{-\pi g^{\prime 2}/4}$. So $2^{-258}$ needs such vectors to be out of reach up to about $15\beta$, beyond the gap of 10.65.

### Bytes per leaf

At $Q=2^{34}$ and $q_V=2^{22}$ we have $L'=L-81.6$. So a 32-byte label costs 21.8 bytes, and a 48-byte label 37.8. The target allows more than either: 64 bytes per leaf on chain, and another 24.4 in the final proof. A body may have 244 per leaf. So with labels this short, Theorem 3 and Corollary 4 are vacuous at the target. To bring the touch bound $p$ down to about $1/2$, a scheme must have $`s'<L'/2`$. Even with empty stubs, that needs a final proof under 44.6 kB, or 77.4 kB with 48-byte labels, against the target's 100 kB.

With labels of 188 bytes or more, Theorem 3(a) gives $`p<1/2`$ at the target itself. Labels of 1 kB and 3 kB, closer to the size of a lattice commitment, give $p=0.09$ and 0.03, or 0.31 and 0.10 in Corollary 4.

For a scheme with $p\le 1/2$, take $q'=2^{22}$, $q_C\le 2^{12}$ and $\eta=2/3$, which leaves about $1/6$ or more beyond $p$ for the failure of $\mathsf{E}$. In the basic system, the inequality of Theorem 3(b)(i) then holds up to $k=4$ at $\varepsilon=2^{-128}$. So if the other errors are small and the language has no such refutations, then for some tuple and slot the verifier meets five or more of the leaf's entries at least about a sixth of the time. Entries need not cost bytes, so this does not exclude the target even with long labels.

If the soundness error grows with the $2^{34}$ queries, to $2^{-94}$, the inequality holds only up to $k=3$. At $\lambda=256$ the two values of $k$ become 9 and 8. Corollary 2 needs many more queries, and for $q'$ from $2^{48}$ to $2^{60}$ it reaches only $k=1$ or 2 at $\lambda=128$.

Corollary 3 comes closest. Take $b=128$, $q_P=2^{22}$, $\eta=2^{-10}$ and the most favorable query count, $q_V=nc$. Since $\gamma\le\eta$, part (b) applies with $n'=4{,}088$, and each root costs 126.3 bits per leaf. The table gives the fewest roots that escape part (a).

| Soundness error | Order of the roots | Roots per leaf | Bytes per leaf | Beyond a 100 kB final proof |
|-|-|-|-|-|
| $2^{-94}$ | any | 4 | 63 | 39 |
| $2^{-94}$ | by index | 5 | 79 | 55 |
| $2^{-128}$ | any | 5 | 79 | 55 |
| $2^{-128}$ | by index | 7 | 111 | 86 |

Beyond the proof, only the last row exceeds the target's 64 bytes. Besides locality and the roots' entropy, it assumes index order and a soundness error that does not grow with the queries. It rests on Theorem 3(b)(ii), whose conclusion is asymptotic and excludes no fixed relation. At $q_V=2^{22}$ the last column runs from 35 to 80 bytes.

### Bits per node

Take $b=\lambda$, $q_V=2^{22}$ and a final proof of 800,000 bits. Theorem 5 then needs at least 7,654 nodes, or 3,443 at $\lambda=256$. But 4,096 leaves give at most 2,048 nodes in the lowest layer, so at this entropy the theorem is vacuous at the target. A query that hashes whole bodies may have far more entropy, though $b$ is set by the most predictable query that (D2) covers, the leaves' own included. If the nodes keep nothing, 2,048 of them are enough from $b=415$ on, and $b=1{,}024$ bounds the loss in completeness by about $p=0.39$. At the thresholds themselves the theorem keeps almost no completeness: $p$ is $7{,}653/7{,}654$ at 7,654 nodes, and 0.998 at $b=415$. Reaching $p=1/2$ takes 15,454 nodes (6,912 at $\lambda=256$), or $b=806$ with 2,048.

At $b=\lambda$, even $2^{20}$ leaves give too few nodes from arity 137 on (305 at $\lambda=256$), but at arity 8 they give plenty. Suppose first that the upper nodes keep nothing. The theorem then bounds the loss in completeness by about $p=0.5$ if the lowest nodes keep fewer than 46 bits, and by about $p=0.9$ if they keep fewer than 88. If the upper nodes also have arity 8 and keep stubs of the same size, the figures are 40 and 77 bits. Escaping the theorem is cheap, however: at that arity, keeping a whole 32-byte challenge at every node costs only 4.6 bytes per leaf.
