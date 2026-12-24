# A lattice certificate that moves cleanly and never grows would give quantum money

In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, anyone who is handed a proof can *rerandomize* it. Without knowing the witness, they turn it into a proof that [cannot be linked to the one it came from](../../goals.md#r18). Tachyon does this by folding a random mask into its recursion ([Chapter 8](../../08-zero-knowledge.md)), but lattices suggest a more direct way. A lattice commitment $l$ is rerandomized by adding $Br$, for a public matrix $B$ and a short vector $r$. Could $l$ carry a publicly checkable *certificate* that vouches for its contents, and that anyone can move along with it, hop after hop, under one fixed check?

Such a certificate may do much more than was asked of it. Call the move *clean* if a quantum computer can run it in superposition and leave no record of the old certificate. A clean move mints quantum banknotes that anyone can verify, and we turn two banknotes with the same serial number into a forged certificate. That gives quantum money. If anyone can prepare the state that the mint starts from, it gives *quantum lightning*, in which anyone can mint and nobody can make two of a kind.

Theorem 2 proves this in two settings, both in the standard model and against quantum attackers. One has wide uniform matrices $B$, and assumes LWE, at the large modulus that Proposition 4 forces, and that certificates stay sound for a matrix of our own design. The other has statistically hiding commitments, sound certificates, and a simulator that makes certificates cleanly from a trapdoor. Building such money or lightning from standard lattice assumptions is an open problem. So the theorem does not rule the certificate out, but it shows how much would come with it.

Three companion results, each with hypotheses of its own, point the same way. A sound certificate that stays valid forever needs a superpolynomial modulus (Proposition 4). A sound proof system whose prover and simulator can reach the same state gives witness encryption with quantum ciphertexts (Theorem 3). And an unlinkable certificate with a fixed linear check can either be forged or be used to find a short lattice vector (Proposition 8).

## The idea

### A certificate that never wears out

Fix a base commitment $`c_0\in\mathbb{Z}_q^N`$. The simplest certificate that $l$ is a rerandomization of $c_0$ is a short vector $p$ with $Bp=l-c_0$. To follow the move from $l$ to $l+Br$, replace $p$ by $p+r$. But $p$ grows as the hops add up, and one day it fails the check $|p|\le b$. We would like a certificate that never wears out.

To say when a certificate is sound, we use commitments whose key $B$ comes in two *modes* that look alike. Under a *hiding* key, a commitment conceals its contents. A *binding* key is an LWE matrix: there is a secret $\hat{s}$ for which $\hat{s}^{\top}B=e^{\top}$ is small, and $\langle\hat{s},l\rangle$ decrypts the commitment, up to some noise. A move adds $\langle e,r\rangle$ to that noise. Decryption tolerates a drift $\langle\hat{s},l-c_0\rangle$ within some set $Z$, say the residues below $q/4$ in size. A *forgery* is a valid pair $(l,p)$ whose drift lies outside $Z$. We write $\varphi$ for the share of residues outside $Z$, here about $1/2$.

Now walk in a straight line. Say that $q=10007$, that the first entry of $e$ is 1, and that moves may have length 10. Add ten times the first column of $B$, again and again. After 251 moves the drift is 2,510, just past $q/4$. Under a hiding key the certificate would still be valid, since it never wears out. Validity is public, so it must be valid under the binding key too, or we would have told the modes apart. We have forged by honest moves alone. The way out is to make $q$ so much larger than a move that nobody has time to finish the walk.

### Minting a banknote

So take a huge $q$ and a wide hiding key, and suppose for now that every commitment $l$ has exactly one certificate $p_l$. A move is then undone by the opposite move, so a quantum computer can run it in place, sending $|l,p_l\rangle$ to $`|l+Br,p_{l+Br}\rangle`$. The eigenvectors of these shifts are Fourier states. With $\omega=e^{2\pi i/q}$, there is one for each $`y\in\mathbb{Z}_q^N`$:

```math
N_y=q^{-N/2}\sum_l\omega^{\langle y,l\rangle}|l,p_l\rangle.
```

A shift by $v$ multiplies $N_y$ by $\omega^{-\langle y,v\rangle}$.

The one valid pair that we start with is a superposition of all the $N_y$. Phase estimation on short moves collapses it to a random one of them, and returns an approximation to the vector of phases $-B^{\top}y/q$. The state is the banknote, and the approximation is its serial number. Anyone can check one against the other by estimating the phases again. This mint is [Zhandry's](https://eprint.iacr.org/2023/1097).

Without the certificates, anyone could pick $y$ and prepare $N_y$ twice by a Fourier transform. With them, that recipe needs certificates for commitments that one has not walked to.

### Two banknotes give a forgery

Suppose that a counterfeiter makes two copies of one $N_y$, by any means. Shift the first by any $v$ and the second by $-v$. The two phases cancel, so the pair is unchanged. But a state that is unchanged by every such shift must have its first commitment spread evenly over the whole space.

Give the reduction a trapdoor with which it can shift by any $v$ it likes. We call these shifts *far moves*. With them it can test whether the pair is unchanged. The test is efficient, so the counterfeiter's output still passes if we hand it a binding key instead. And under a binding key, a valid pair with a uniform commitment is a forgery with probability $\varphi$. We need only measure it.

The test needs both copies. A far move multiplies a single banknote by a phase that depends on $y$, and the serial number gives $y$ only as the secret of an LWE instance. The second copy supplies the missing reference.

The difficulty is the trapdoor. An ordinary lattice trapdoor for $B$ cannot survive the switch, because under a binding key most shifts are not $Br$ for any short $r$. Theorem 2 gets around this in two ways. Part (a) builds the key from two matrices, one for the mint to walk on and one to carry the trapdoor. It switches the first and runs the test while the trapdoor still works, then drops the trapdoor and switches the second. Part (b) uses the simulator's trapdoor, which makes a certificate anywhere without walking there. That one does survive, since it is made without any secret of $B$.

## A. Certificates and clean moves

**Notation.** The modulus $q>2^{11}$ is prime, $k=\lceil\log_2 q\rceil$, and $\lambda$ is the security parameter. We write $e(x)=e^{2\pi ix}$ and $\omega=e(1/q)$. The Euclidean norm is $|\cdot|$, the norm of a quantum state or operator is $\Vert\cdot\Vert$, and SD is statistical distance. A distribution $D$ has the state $|D\rangle=\sum_p\sqrt{D(p)}|p\rangle$. We treat gates as exact; finite precision adds $2^{-\lambda}$ to each error term.

**Leaving nothing behind.** Any record that a circuit leaves in its workspace would spoil the interference that the mint needs. So we start a circuit's ancillas at zero, and reject the run unless they end at zero. What a circuit $U$ then does is its *accept operator* $(I\otimes\langle 0|)U(I\otimes|0\rangle)$. This is a contraction: its norm is at most 1. Errors add up, in that products and tensor products of contractions that are $\delta_i$-close are $\sum\delta_i$-close. The norm of a controlled operator is the largest norm over the values of its control.

A unit vector $P$ is *$`\delta`$-clean from $a$* if an efficient circuit $A_a$, controlled on $a$, prepares it and returns its ancillas to zero: $\Vert A_a|0\rangle-P\otimes|0\rangle\Vert\le\delta$.

**Certificates.** The key is $`B\in\mathbb{Z}_q^{N\times m'}`$. A commitment is $`l\in\mathbb{Z}_q^N`$. It is rerandomized to $l+Br$, where $r\in\mathbb{Z}^{m'}$ is *short*: $|r|\le\beta$, with $1\le\beta\le 2^{\mathrm{poly}}$. An efficient $\mathsf{Setup}(B)$, which uses no secret of $B$, outputs public data $K$ that include a base commitment $c_0$. A public deterministic $\mathsf{Ver}(l,p)$ checks a certificate $p$. There is one check, with no level or hop counter.

A commitment may have many certificates, and moves may be randomized. So in place of the single certificate $p_l$ we ask for a fixed superposition of valid certificates at each $l$, which a move carries to the one at $l+Br$. We also let a move remember a little: certificates may fall into hidden *blocks*, which moves preserve.

Precisely, a hiding key $(B,K)$ is *good* if there are unit vectors $`P_{l,g}`$ with the two properties below, one for every $`l\in\mathbb{Z}_q^N`$ and every $g$ in a common set of blocks. Each $`P_{l,g}`$ is supported on certificates valid at $l$, and for each $l$ they are orthonormal. All but a share $\mu$ of hiding keys must be good.

**(Move)** A public circuit has, on every key, an accept operator $`\sum_{l,r}|l+Br,r\rangle\langle l,r|\otimes T_{l,r}`$, where $`T_{l,r}`$ is zero on certificates invalid at $l$. On good keys, for every $l$ and every $|r|\le\beta$,

```math
\Big\Vert T_{l,r}-\sum_g|P_{l+Br,g}\rangle\langle P_{l,g}|\Big\Vert\le\delta_T.
```

**(Seed)** A *start state* is a state that, on good keys, is $\delta_0$-close to a unit vector in the span of the $`P_{c_0,g}`$. Either anyone can make one from $K$, and we call start states *public*, or Setup outputs $t$ of them, the number that one banknote uses.

**Long moves.** We move along a longer vector $x\in\mathbb{Z}^{m'}$ by cutting it into $j$ short ones. If $\beta\ge 2\sqrt{m'}$ and $j\ge 2|x|/\beta$, the vectors $\lfloor ix/j\rfloor-\lfloor(i-1)x/j\rfloor$ for $i=1,\ldots,j$ sum to $x$ and have norm at most $|x|/j+\sqrt{m'}\le\beta$. If only $\beta\ge\sqrt{m'}$, the length that a bit vector can reach, then $j=2J$ is enough for any integer $J\ge|x|/\beta$. The first $J$ moves are each $x/J$ rounded toward zero, of norm at most $\beta$. What remains has entries below $J$ in size, so the same cut makes it $J$ vectors with entries in $`\{-1,0,1\}`$, of norm at most $\sqrt{m'}$. For smaller $\beta$, use $j\ge\sqrt{m'}|x|$ moves of length 1 or 0. The ideal operators multiply to the ideal operator for $x$, so the long move has error $j\delta_T$. We write $j(X)\ge 1$ for the number of moves that covers all $|x|\le X$, and run exactly that many whatever $x$ is.

**Lightning and money.** In quantum lightning, a setup publishes a mint, and a verifier that either returns a serial number or rejects. No efficient adversary can make two registers, possibly entangled, that are accepted with the same serial number ([Zhandry](https://eprint.iacr.org/2017/1080), Definition 3.2). A money *mini-scheme*, as defined by [Aaronson and Christiano](https://eprint.iacr.org/2012/171), asks less. A bank makes one serial number and one banknote, and no efficient adversary can turn them into two registers that pass under that number.

## B. Which moves are clean

(Move) is a quantum condition, and we care about classical schemes. The link is statistical unlinkability. If the new certificate has the same distribution whichever certificate it came from, then a quantum computer can hope to prepare that distribution as a state, and erase the old certificate by running the opposite move backward.

First it must erase the randomness that it used. It can do so when that randomness is *explainable*: given the input and the output, one can prepare the superposition of all the randomness that might have led from one to the other.

**Lemma 1 (explainable randomness).** Let $p=F(a;\kappa)$, with randomness $\kappa\sim n_a$, have distribution $D_a$, where $\mathrm{SD}(D_a,D)\le\varepsilon$. Suppose that $|n_a\rangle$ is $\delta$-clean from $a$, and that the posterior $|n_a(\cdot\mid p)\rangle$ is $\delta$-clean from $(a,p)$. Then $|D\rangle$ is $(2\delta+\sqrt{2\varepsilon})$-clean from $a$.

*Proof.* Prepare $|n_a\rangle$ and compute $F$. Up to $\delta$, the state is $\sum_p\sqrt{D_a(p)}|n_a(\cdot\mid p)\rangle|p\rangle$. Inverting the posterior's circuit gives $|0\rangle|D_a\rangle$, up to another $\delta$. Finally, $(\sqrt{x}-\sqrt{y})^2\le|x-y|$ gives $\Vert|D_a\rangle-|D\rangle\Vert^2\le 2\varepsilon$. ∎

**Lemma 2 (clean adaptation).** Let the blocks partition the valid pairs, with $`P_{l,g}`$ supported on block $g$. Suppose that $`P_{l+Br,g}`$ is $\delta$-clean from $(l,p,r)$, for every valid $(l,p)$ in block $g$ and every $|r|\le\beta$. Then (Move) holds with $\delta_T=2\delta$. A valid pair $(c_0,p_0)$ in $K$ gives public start states with $\delta_0=\delta$.

*Proof.* Put $l'=l+Br$. The first half of the circuit, $J$, runs Ver and prepares a new register $p'$ from $(l,p,r)$. We then add $Br$ to $l$. The second half, $J'$, inverts the circuit for $(l',p',-r)$ on the old register $p$, and requires zero there.

Write $g(p)$ for the block of a valid certificate. The first half is $\delta$-close to the map $`J_0:|p\rangle\mapsto|p\rangle\otimes P_{l',g(p)}`$, which is zero on invalid $p$. On valid $p'$, the second half is $\delta$-close to $`J'_0:\phi\otimes|p'\rangle\mapsto\langle P_{l,g(p')},\phi\rangle|p'\rangle`$. The range of $J_0$ has only valid $p'$, so $`J'J-J'_0J_0=J'(J-J_0)+(J'-J'_0)J_0`$ has norm at most $2\delta$. And $`J'_0J_0|p\rangle=\langle P_{l,g(p)}|p\rangle P_{l',g(p)}`$, which is the ideal operator because the blocks are disjoint. For a start state, run the preparing circuit at $(c_0,p_0,0)$. ∎

With one block, the two lemmas cover every move with explainable randomness whose output, for every valid input and each $r$, is statistically close to a distribution $D(l+Br)$ on valid certificates. Several blocks cover deterministic moves whose result does not depend on the path taken. A block then holds one certificate for each commitment.

There is a second way to erase: the move may simply permute certificates and randomness together.

**Lemma 3 (reversible moves).** Let $V_l$ be the nonempty set of certificates valid at $l$, and $C$ the set from which the move draws its randomness. Let an efficient circuit prepare the uniform superposition over $C$ and return its ancillas to zero, as for bit strings of a fixed length. For each $l$ and short $r$, let $`\iota:V_l\times C\to V_{l+Br}\times C`$ be a bijection, efficient in both directions. Suppose that on uniform randomness its first output is $\varepsilon$-close to one distribution $D$, for every valid input. Then (Move) holds with one block, $P_l$ uniform on $V_l$, and $\delta_T=\sqrt{8\varepsilon}$.

*Proof.* Run Ver and prepare the uniform superposition over $C$. Apply $\iota$ in place, by computing it and then erasing its input with the inverse. Project back on the uniform superposition. The resulting matrix is $T(p',p)=\Pr[p'\mid p]$.

Since $\iota$ is a bijection, $`|V_l|=|V_{l+Br}|`$ and every row and column of $T$ sums to 1. The average column is uniform, so $D$ is $\varepsilon$-close to uniform. Hence each column of $`T-|P_{l+Br}\rangle\langle P_l|`$ has $\ell_1$ norm at most $4\varepsilon$, and each row has at most 2. By the Schur test, the operator norm is at most the geometric mean of these two bounds. ∎

Lemma 3 leaves (Seed) as a separate hypothesis, which Lemma 1 can supply when its own hypotheses hold.

## C. Walking to a forgery

The straight walk needs neither a clean move nor a quantum computer. It needs only that the caller chooses $r$, and that validity lasts for about $q/\beta$ moves.

**Proposition 4 (the walk).** Let $K$ hold a valid pair $(c_0,p_0)$, and suppose the following.

- A classical algorithm adapts certificates along short moves. Under a hiding key, any fixed walk of at most $q/\lfloor\beta\rfloor+1$ moves from $(c_0,p_0)$ ends in a valid pair, except with probability $\gamma$.
- Binding keys satisfy $\hat{s}^{\top}B=e^{\top}$, and are $\varepsilon_m$-indistinguishable from hiding keys.
- The set $`Z\subset\mathbb{Z}_q`$ has density $1-\varphi$. Under a binding key, $\varepsilon_B$ bounds the probability of finding a valid $(l,p)$ with $\langle\hat{s},l-c_0\rangle\notin Z$.

Then, with both errors taken against classical time $(q/\beta)\cdot\mathrm{poly}$,

```math
\varepsilon_B\ge\varphi\Pr[e_1\ne 0]-\gamma-\varepsilon_m.
```

*Proof.* Draw $v$ uniformly from $`\{0,\ldots,q-1\}`$, and add $v$ times the first column of $B$, in steps of at most $\lfloor\beta\rfloor$. Validity of the endpoint is a public test, so under the binding key it fails with probability at most $\gamma+\varepsilon_m$. There the drift is $\langle\hat{s},l-c_0\rangle=ve_1$, which is uniform when $e_1\ne 0$. ∎

So if $\varphi\Pr[e_1\ne 0]-\gamma\ge 1/\mathrm{poly}$, then either soundness or the indistinguishability of the modes has at most $\log_2(q/\beta)+O(\log\lambda)$ bits of security, measured as time over advantage. The ratio $q/\beta$ must be superpolynomial. A certificate that wears out after a bounded number of hops, like $p+r$, escapes the proposition.

**Noise shortens the walk.** Suppose that $Z\subset(-q/4,q/4)$ and $`2^i\le|e_1|<2^{i+1}\le q/4`$. The fixed multiplier $v=\lfloor q/2^{i+2}\rfloor+1$ has $`q/4<v|e_1|<3q/4`$, so about $q/(\beta|e_1|)$ moves suffice. The probability that $|e_1|$ lies in that range replaces $\varphi\Pr[e_1\ne 0]$.

**Other tolerated sets.** Decryption over a ring may tolerate some other set, of density $1-\varphi$ in $`\mathbb{Z}_q^N`$ and depending on the key. Then walk along all the columns, by a total $r$ that is uniform in $`\mathbb{Z}_q^{m'}`$. This takes $m'$ times as many moves. When $B$ is onto, $Br$ is uniform, so $\Pr[B\text{ onto}]$ replaces $\Pr[e_1\ne 0]$.

**Clean moves can walk too.** Under (Move) and (Seed), the same walk runs quantumly on a start state, with $\gamma\le\mu+2\delta_0+2j\delta_T$ for $j$ moves, and with both errors taken against quantum time. With negligible errors this still rules out polynomial $q/\beta$. But it is vacuous once $j\delta_T\ge 1/2$, so (Move) alone forces only $\log_2(q/\beta)\gtrsim\min(\text{security bits},\log_2(1/\delta_T))$.

The moves of Lemmas 2 and 3 can go the whole way. Suppose that on good keys a move from any valid pair, along any short $r$, gives a valid pair with probability at least $1/2$. The certificate is classical and Ver is public, so we can retry each move up to $\lambda+k$ times, and then $\gamma\le\mu+2^{1-\lambda}$. For Lemma 2 we measure the new certificate after each move, and the time is quantum.

## D. From short moves and far moves to lightning

Both parts of Theorem 2 run the same argument, so we give it once, without lattices. Its three hypotheses are the three things that the idea used: short moves to mint with, far moves for the reduction, and a switch to a world in which valid pairs cannot be spread out.

Let $`W=\mathbb{Z}_q^n`$, and let the space $\mathcal{H}$ have basis $|c,p\rangle$, with $c\in W$. There is a public validity test, and $\Pi_V$ projects on valid pairs. Two efficient samplers, *world 1* and *world 2*, each output a reference string $\mathsf{crs}$, a trapdoor $\mathsf{tk}$ and start states. World 1 is the real one, and $\mathsf{tk}$ is used only in the proof. All but a share $\mu$ of the pairs $(\mathsf{crs},\mathsf{tk})$ of world 1 are *good keys*.

**(W) Short walk.** On good keys, a subspace $F\subseteq\mathcal{H}$ has an orthonormal basis $`N_{g,\theta}`$, indexed by a block $g$ and a vector of phases $\theta\in(\mathbb{R}/\mathbb{Z})^m$. Distinct $\theta$ are at Euclidean distance at least $D_0$, where $D_0$ is public and $2^{-\mathrm{poly}}\le D_0\le 1$. The ideal walk along $\rho\in\mathbb{Z}^m$ is $`G^{\rho}N_{g,\theta}=e(\langle\theta,\rho\rangle)N_{g,\theta}`$. Put $R=7(m+\lambda)/D_0$. A public circuit has an accept operator $\Gamma$ that is $\delta_1$-close to $`\sum_{\rho}|\rho\rangle\langle\rho|\otimes G^{\rho}\Pi_F`$, on controls $|\rho|\le R$ and on all of $\mathcal{H}$. Here $\Pi_F$ projects on $F$. Each start state is $\delta_0$-close to a unit vector of $F$.

**(T) Far moves.** Two efficient circuits that use $\mathsf{tk}$, controlled on $v\in W$, have accept operators $M_v$ and $`M'_v`$ on $\mathcal{H}$. On every key of both worlds, $M_v$ checks validity and shifts by $v$. That is, $`M_v=M_v\Pi_V=\sum_c|c+v\rangle\langle c|\otimes C_{v,c}`$, for some contractions $`C_{v,c}`$. Put

```math
X=q^{-n}\sum_vM_v\otimes M'_v,\qquad\mathrm{Eq}=\mathrm{span}\{N_{g,\theta}\otimes N_{g',\theta}\}.
```

So $X$ is the average far move on two registers, and Eq holds the pairs with equal phases. On good keys, $X$ is $\delta_2$-close in operator norm to a contraction $X_0$ that fixes every vector of Eq.

**(S) Switch.** The two worlds are $\varepsilon_m$-indistinguishable given $\mathsf{crs}$, $\mathsf{tk}$ and the start states. Each key of world 2 has a tolerated set $Y\subseteq W$ of density at most $1-\varphi$. In world 2, given $\mathsf{crs}$ and the start states but not $\mathsf{tk}$, a valid $(c,p)$ with $c\notin Y$ is found with probability at most $\varepsilon_2$.

### The scheme

Put $\sigma=7\sqrt{m+\lambda}/D_0$, let $L\ge\sigma^2$ be a power of two, and put $E=LD_0/7$. Then $R=\sigma\sqrt{m+\lambda}\le L/7$ and $E=(L/\sigma)\sqrt{m+\lambda}$. Phases will be read on a scale of $L$, with error at most $E$, and on that scale distinct phases are at least $7E$ apart. Write $f_s(x)=e^{-\pi|x|^2/s^2}$ for the Gaussian of width $s$.

- *Phase estimation* prepares amplitudes proportional to $`f_{\sigma}(\rho)`$ on $|\rho|\le R$, in a register $`\mathbb{Z}_L^m`$. It runs $\Gamma$, and applies the Fourier transform modulo $L$ to that register.
- The *mint* runs phase estimation on a start state, and measures the outcome $`b\in\mathbb{Z}_L^m`$.
- The *test* $T_b$ runs phase estimation coherently. It measures one bit, which says that the run was not rejected and that its outcome $b'$ is within $2E$ of $b$ modulo $L$. Then it reverses the circuit.
- A *banknote* is $t$ registers minted under one $\mathsf{crs}$, together with $(b_1,\ldots,b_t)$. The verifier measures the $b_i$ and runs the $t$ tests. If all pass, it outputs the serial number $(b_1,\ldots,b_t)$.

We use $t$ registers because a single uniform commitment may well land in the tolerated set. The same registers can also pass under several nearby serial numbers, which does no harm to uniqueness.

**Lemma 5 (phase estimation).** With the ideal $\Gamma$, phase estimation maps $`N_{g,\theta}`$ to $`\chi_{\theta}\otimes N_{g,\theta}`$, for a unit vector $`\chi_{\theta}`$. The part of $`\chi_{\theta}`$ on outcomes farther than $E$ from $L\theta$ modulo $L$ has norm at most $\nu=4e^{-(3m+5\lambda)/2}$.

The reason is that the Fourier transform turns a Gaussian of width $\sigma$, twisted by the phases $\theta$, into a Gaussian of width $L/\sigma$ centered at $L\theta$. The appendix has the calculation.

**Theorem 1 (correctness and uniqueness).** Assume (W), (T) and (S). An honest banknote is rejected with probability at most $\mu+2t(\delta_0+2\delta_1+\nu^2)$. It passes $n_v$ verifications in a row, except with probability at most $\mu+2t(\delta_0+2n_v\delta_1+n_v\nu^2)$.

Let an adversary, possibly with quantum advice, be given $\mathsf{crs}$ and the start states. Suppose that with probability $\varepsilon_c$ it outputs two banknotes that are accepted with equal serial numbers. With $\eta=2t\delta_1+t\delta_2+\nu$,

```math
\varepsilon_c\le\mu+\Big(\eta+\sqrt{\varepsilon_m+\big(\sqrt{t\varepsilon_2}+(1-\varphi)^{t/2}\big)^2}\Big)^2,
```

where $\varepsilon_m$ and $\varepsilon_2$ are taken against algorithms that run the adversary once.

In the bound, $\eta$ collects the errors of the circuits, $\varepsilon_m$ pays for the switch, and $t\varepsilon_2$ pays for a forgery. The term $(1-\varphi)^t$ bounds the probability that $t$ uniform commitments are all tolerated.

*Proof.* For correctness, fix a good key and one of the $t$ registers. On a unit vector $`\sum\alpha_{g,\theta}N_{g,\theta}`$, the ideal mint and test give $`\sum\alpha_{g,\theta}\chi_{\theta}\otimes\chi_{\theta}\otimes N_{g,\theta}`$. By Lemma 5, the accepted part has squared norm at least $1-2\nu^2$. The real accepted norm is smaller by at most $\delta=\delta_0+2\delta_1$, so rejection has probability at most $2\nu^2+2\delta$.

The test measures one bit and reverses, so when it almost surely passes it barely disturbs the banknote. To count this over $n_v$ verifications, keep only the branch in which each test but the last passes and, once reversed, leaves its work registers at zero. There a test with accepting operator $\Lambda_b$ acts as $`\Lambda_b^{*}\Lambda_b`$, which is $2\delta_1$-close to its ideal form. The ideal form is diagonal in the $`N_{g,\theta}`$, with eigenvalue at least $1-\nu^2$ when $b$ is within $E$ of $L\theta$. So the ideal accepted part has squared norm at least $(1-\nu^2)^{2n_v}\ge 1-2n_v\nu^2$, and $\delta$ becomes $\delta_0+2n_v\delta_1$.

For uniqueness, fix the key and the measured serial numbers. If the numbers agree, let $\psi\in(\mathcal{H}\otimes\mathcal{H})^{\otimes t}\otimes\mathrm{Env}$ be the adversary's output, purified to a unit vector. Otherwise let $\psi=0$. Let $\mathcal{T}$ be the tensor product of the accepting operators of the $2t$ tests, before reversal. Then $`\varepsilon_c=\mathbb{E}_1\Vert\mathcal{T}\psi\Vert^2`$, where $`\mathbb{E}_i`$ is the expectation in world $i$. Let $`\mathcal{T}_0`$ be the ideal form of $\mathcal{T}$, and let $\Pi$ project on $\mathrm{Eq}^{\otimes t}\otimes\mathrm{Env}$.

*Step 1: accepted pairs have equal phases.* On a good key, $`\mathcal{T}_0^{*}\mathcal{T}_0`$ is zero off $F^{\otimes 2t}$ and diagonal in the product basis. If $L\theta$ is farther than $3E$ from $b$, every accepted outcome is farther than $E$ from $L\theta$, so the ideal $T_b$ accepts $`N_{g,\theta}`$ with norm at most $\nu$. At most one $L\theta$ is within $3E$ of $b$, because $`6E<LD_0`$. A product basis vector outside $\mathrm{Eq}^{\otimes t}$ has $`\theta_i\ne\theta'_i`$ for some $i$, and both are tested against $b_i$. So $`\Vert\mathcal{T}_0(1-\Pi)\Vert\le\nu`$, and $\Vert\mathcal{T}\psi\Vert\le\Vert\Pi\psi\Vert+\nu+2t\delta_1$.

*Step 2: such pairs survive far moves.* Put $Q=X_0^{\otimes t}\otimes I$. We claim that $\Vert Q\psi\Vert\ge\Vert\Pi\psi\Vert$. If $\Pi\psi\ne 0$, let $u=\Pi\psi/\Vert\Pi\psi\Vert$. Since $Q$ is a contraction with $Qu=u$, we have $`\Vert Q^{*}u-u\Vert^2\le 2-2\mathrm{Re}\langle u,Qu\rangle=0`$. So $`\Vert Q\psi\Vert\ge|\langle Q^{*}u,\psi\rangle|=\Vert\Pi\psi\Vert`$. Now put $x=\Vert X^{\otimes t}\psi\Vert$. On good keys $\Vert\mathcal{T}\psi\Vert\le x+\eta$, and Minkowski's inequality gives $`\varepsilon_c\le\mu+(\eta+\sqrt{\mathbb{E}_1x^2})^2`$.

*Step 3: they still survive after the switch.* Given $\mathsf{tk}$, the operator $X$ is the accept operator of an efficient circuit: prepare the uniform superposition of $v$, apply $`M_v\otimes M'_v`$, and project back on that superposition. So $\mathbb{E}x^2$ is the acceptance probability of an efficient test, and $`\mathbb{E}_1x^2\le\mathbb{E}_2x^2+\varepsilon_m`$.

*Step 4: a state confined to the tolerated set seldom survives.* Fix a key of world 2. Separating out the commitment of the first register, we have $`X=q^{-n}\sum_{c,c'}|c'\rangle\langle c|\otimes C_{c'-c,c}\otimes M'_{c'-c}`$. For $`\phi=\sum_{c\in Y}|c\rangle\phi_c`$, the Cauchy–Schwarz inequality gives

```math
\Vert X\phi\Vert^2\le q^n\cdot q^{-2n}\Big(\sum_c\Vert\phi_c\Vert\Big)^2\le(1-\varphi)\Vert\phi\Vert^2.
```

Let $\Pi_Y$ project on $c\in Y$ in the first register of a pair. Then $\Vert(X\Pi_Y)^{\otimes t}\Vert\le(1-\varphi)^{t/2}$. Since $X=X(\Pi_V\otimes I)$, it follows that $x\le y+(1-\varphi)^{t/2}$, where $y=\Vert\Pi_V^{\otimes t}(1-\Pi_Y^{\otimes t})\psi\Vert$.

*Step 5: the rest is a forgery.* Measure the $t$ registers of the first banknote. With probability $y^2$, all are valid pairs and at least one has $c\notin Y$. Outputting a random one of them needs no $\mathsf{tk}$, so $`\mathbb{E}_2y^2\le t\varepsilon_2`$. Minkowski's inequality finishes the proof. ∎

**Corollary 6 (lightning and money).** Let $\varphi\ge 1/\mathrm{poly}$ and $t=\lceil\lambda/\varphi\rceil$, and let all errors be negligible. With public start states, the scheme is quantum lightning. With either kind of start state it is a money mini-scheme, complete on average over keys.

*Proof.* We have $(1-\varphi)^t\le e^{-\lambda}$. With public start states, the game of Theorem 1 is the uniqueness game of lightning. For money, the bank samples a fresh $\mathsf{crs}$ and start states for each banknote. It puts $\mathsf{crs}$, all parameters and the ordered $b_i$ in the serial number. A counterfeiter becomes an adversary for Theorem 1 if we first run the mint on the start states. ∎

Aaronson and Christiano get full public-key money from a mini-scheme by signing its serial numbers, with signatures secure against quantum chosen-message attacks (their Theorem 16). Their definition asks for completeness on every banknote, where Corollary 6 gives it on average.

## E. Lattice commitments

It remains to find (W), (T) and (S) in a lattice scheme. We let the mint walk in the first $n\le N$ coordinates of the commitment. Put $l(c)=c_0+(c;0)$ for $c\in W$, where the semicolon stacks one vector or matrix on another, and call $(c,p)$ valid if $\mathsf{Ver}(l(c),p)=1$.

The short walk needs moves that stay in those coordinates, and whose phases tell the Fourier states apart.

**Lemma 7 (the short walk).** Let $S\in\mathbb{Z}^{m'\times m}$ be public, with $BS=(A;0)$. Suppose that $A^{\top}z/q$ is at distance at least $D_0$ from $\mathbb{Z}^m$, for all $z\ne 0$ in $W$. Then (Move) and (Seed) give (W), with $`\delta_1=j(\Vert S\Vert R)\,\delta_T`$. If $A\rho$ is $\varepsilon_A$-close to uniform for some distribution on $|\rho|\le R_0$, then we may take $D_0=(1-2\varepsilon_A)/(2\pi R_0)$.

*Proof.* Let $F$ be spanned by the $`|c\rangle P_{l(c),g}`$. It has the basis

```math
N_{g,y}=q^{-n/2}\sum_c\omega^{\langle y,c\rangle}|c\rangle P_{l(c),g},\qquad y\in W.
```

The circuit embeds $c$ as $l(c)$, moves along $S\rho$, and undoes the embedding, which it can do because $l(c)+BS\rho=l(c+A\rho)$. The ideal move is zero off $F$, and multiplies $`N_{g,y}`$ by $\omega^{-\langle y,A\rho\rangle}$. So $\theta=-A^{\top}y/q$, and distinct $y$ have phases at least $D_0$ apart. A start state with $c=0$ is close to $F$.

For the last claim, take $z\ne 0$ and let $d$ be the shortest representative of $A^{\top}z/q$ modulo $\mathbb{Z}^m$. Then $`2\varepsilon_A\ge|\mathbb{E}\,\omega^{\langle z,A\rho\rangle}|=|\mathbb{E}\,e(\langle d,\rho\rangle)|\ge 1-2\pi R_0|d|`$. ∎

For (T), we want $M_v$ and $`M'_v`$ ideally to shift $F$ by $v$ and by $-v$. Then $X_0$ multiplies $`N_{g,y}\otimes N_{g',y'}`$ by $`\mathbb{E}_v\,\omega^{\langle y'-y,v\rangle}`$, which is 1 if $y=y'$ and 0 otherwise. So $X_0$ is exactly the projector on Eq.

### A key with room for a trapdoor

Let $N=n+n'$ and $m'=m+m_1$, where $m\ge\max(2n\log_2 q,\lambda)$ and $m_1\ge 2Nk+2\lambda$. For $`A\in\mathbb{Z}_q^{n\times m}`$, $`C\in\mathbb{Z}_q^{N\times m_1}`$ and uniform $`R_1\in\{0,1\}^{m_1\times m}`$, put

```math
B=[(A;0)-CR_1\mid C].
```

A move along $(\rho;R_1\rho)$ shifts the commitment by $(A\rho;0)$, so the mint sees only $A$. A move along $(0;r)$ shifts it by $Cr$, so a trapdoor for $C$ gives far moves. We can switch $A$ to an LWE matrix while that trapdoor goes on working. The forger at the end of Theorem 1 needs no trapdoor, so we can then drop it and switch $C$ too. The result is a binding key, which we call the *planted key*.

To define it, fix noise distributions $\chi$ and $\chi'$, the second symmetric about 0, and an efficiently decidable $`Z\subset\mathbb{Z}_q`$ of density $1-\varphi$. Draw uniform $`s\in\mathbb{Z}_q^{n-1}\times\{1\}`$ and $`s'\in\mathbb{Z}_q^{n'}`$, and put $\hat{s}=(s,-s')$. Draw $e\sim\chi^m$ and $e'\sim\chi^{\prime m_1}$. Let $A$ and $C$ be uniform subject to $s^{\top}A=e^{\top}$ and $\hat{s}^{\top}C=-e^{\prime\top}$. Then $\hat{s}^{\top}B=(e^{\top}+e^{\prime\top}R_1,-e^{\prime\top})$, so $B$ is a binding key with noise at most $`|e|_{\infty}+m_1|e'|_{\infty}`$.

**Planted soundness.** Given $(B,R_1,K)$ and the start states for a planted key, a valid $(l,p)$ with $\langle\hat{s},l-c_0\rangle\notin Z$ is found with probability at most $\varepsilon_B$.

This is an extra hypothesis. We do not derive it from soundness under the scheme's own binding keys, because $R_1$ is public and correlated with the noise. It does follow from a statistical condition. Suppose that for every key with $`\hat{s}_n=1`$ and noise within the bound above, a valid pair with drift outside $Z$ exists with probability at most $\varepsilon$ over Setup. Then $\varepsilon_B\le\varepsilon$.

The planted key binds a single linear function of the commitment, with coefficient 1 on row $n$ and uniform coefficients on the other rows. So it fits commitments to one value, and we do not treat commitments with several message rows.

### The theorem

**Theorem 2 (clean moves give money or lightning).** Assume (Move) and (Seed).

(a) *Wide uniform keys.* Let hiding keys be uniform, with the dimensions above, and assume planted soundness. Let $\varepsilon_L$ be the advantage for decision LWE in dimension $n-1$, with $m$ samples and noise $\chi$. Let $`\varepsilon'_L`$ be that in dimension $n'$, with $m_1$ samples and noise $\chi'$. Put

```math
\nu'=m'2^{-\lambda}+2^{-0.49m},\qquad j_1=j\big(28(m+\lambda)\sqrt{1+mm_1}\big),\qquad j_2=j(m_1^{3/2}).
```

Then Theorem 1 applies with a share $\mu+\nu'$ of bad keys, and with

```math
D_0=1/4,\quad\delta_1=j_1\delta_T,\quad\delta_2=2j_2\delta_T,\quad\varepsilon_m=\varepsilon_L,\quad\varepsilon_2=\varepsilon_B+\varepsilon'_L+\nu'.
```

Drawing $C$ uniformly, without a trapdoor, costs $\nu'$ more. The reference string can then be made from public randomness, if Setup needs only public randomness. Those coins then count as part of $K$, in planted soundness too.

(b) *A clean simulator.* Let there be one block, let $\beta\ge 2\sqrt{m'}$, and let $\mathsf{Setup}(B)$ also output a trapdoor $\mathsf{td}$. Suppose the following.

- On good keys, the vector $P_l$ of (Move) is $\delta$-clean from $(\mathsf{td},l)$, for every $l$.
- On good keys, $Br$ is $1/4$-close to uniform on $`\mathbb{Z}_q^N`$, for some distribution on $|r|\le\beta$.
- Hiding keys and binding keys are both efficiently samplable, and are $\varepsilon_m$-indistinguishable.
- Each binding key has a tolerated set of density at most $1-\varphi$. Given $(B,K)$ and the start states, but not $\mathsf{td}$, a valid $(l,p)$ with $l-c_0$ outside that set is found with probability at most $\varepsilon_2$.

Then Theorem 1 applies with $\delta_1=(176(m'+\lambda)+1)\delta_T$ and $\delta_2=4\delta$.

In both cases, negligible errors and $\varphi\ge 1/\mathrm{poly}$ give a money mini-scheme, and give quantum lightning if the start states are public.

The counts $j_1$ and $j_2$ are polynomial, so a negligible error per move is enough. The theorem does not ask for a huge modulus, but by Section C its hypotheses cannot hold with negligible errors and $\varphi\ge 1/\mathrm{poly}$ unless $q/\beta$ is superpolynomial.

When $Z\subset(-q/4,q/4)$, the same holds for the ratio of $q$ to $\beta$ times the noise. In part (a), planted and uniform keys are $`(\varepsilon_L+\varepsilon'_L+\nu')`$-indistinguishable, so the shorter walk of that section runs along a column of either block of the planted key. Both LWE assumptions are then taken at a superpolynomial ratio of modulus to noise. So are the binding keys of part (b), when they are LWE matrices with such a tolerated set. Over rings, at a quasi-polynomial or larger ratio, we take Ring-LWE [only below quasi-polynomial quantum time](../../conventions.md#block-sizes).

The proof of part (a) plants a trapdoor and LWE samples in the reference string, so public randomness for it must have full length. To expand it from a short seed, our proof needs a programmable random oracle, read at inputs fixed before the game, and advice that does not depend on the oracle. The reductions set those values at the start and simulate the rest of the oracle, which adds to their time.

*Proof.* (a) The reference string is $(B,R_1,K)$. We give $C$ a trapdoor in the manner of [Micciancio and Peikert](https://eprint.iacr.org/2011/501): $C=[\bar{C}\mid G-\bar{C}R_2]$, where $`G\in\mathbb{Z}_q^{N\times Nk}`$ is the binary gadget matrix, $\bar{C}$ is uniform, and $\mathsf{tk}=R_2$ is a matrix of uniform bits. The maps $r\mapsto Cr$ on bit vectors form a universal hash family. So by the leftover hash lemma, each column of $\bar{C}R_2$ costs at most $2^{-\lambda}/2$ in distance from uniform, as does each column of $CR_1$ for uniform $C$. Hence $C$ is $m'2^{-\lambda}$-close to uniform, and so is $B$, for every $A$.

*Short walk.* The matrix $S=(I;R_1)$ has $BS=(A;0)$ and $\Vert S\Vert^2\le 1+mm_1$. In world 1, $A$ is uniform. For $z\ne 0$ the vector $A^{\top}z$ is then uniform, and at most $(q+1)/2$ residues are below $q/4$ in size. So $`|A^{\top}z|_{\infty}\ge q/4`$ for all $z\ne 0$, except with probability $q^n2^{-0.999m}\le 2^{-0.49m}$, as in [Gentry, Peikert and Vaikuntanathan](https://eprint.iacr.org/2007/432). Lemma 7 gives (W) with $D_0=1/4$.

*Far moves.* Let $`r(v)=(R_2;I)\,\mathrm{bits}(v;0)`$. Then $Cr(v)=(v;0)$ and $|r(v)|\le m_1^{3/2}$. Let $M_v$ move along $(0;r(v))$, and $`M'_v`$ along its negative. These have the form that (T) requires on every key, by the first sentence of (Move). On good keys the error is $2j_2\delta_T$.

*First switch.* In world 2, row $n$ of $A$ is $`e^{\top}-\sum_{i<n}s_iA_i`$, where the $A_i$ are the other rows. This is an LWE switch, in which the reduction samples $C$, $R_1$, $R_2$, $K$ and the start states itself. So $\varepsilon_m=\varepsilon_L$. Put $`Y=\{c:\langle s,c\rangle\in Z\}`$, which has density $1-\varphi$ since $s_n=1$.

*Second switch.* It remains to bound $\varepsilon_2$. The forger's success can be decided from $s$, without $\mathsf{tk}$, so we may make $C$ uniform at a cost of $\nu'$. Write row $n$ of $C$ as $`z^{\top}-\sum_{i<n}s_iC_i`$ with $z$ uniform, which leaves its distribution unchanged. At a cost of $`\varepsilon'_L`$, switch $z^{\top}$ to $`s^{\prime\top}C_{\mathrm{low}}-e^{\prime\top}`$, where $`C_{\mathrm{low}}`$ is the last $n'$ rows of $C$. We have reached the planted key, and $\langle\hat{s},l(c)-c_0\rangle=\langle s,c\rangle$. So the forger now succeeds with probability at most $\varepsilon_B$.

(b) Take $n=N$, $S=I$ and $\mathsf{tk}=\mathsf{td}$, and let the two key modes be the two worlds. The trapdoor survives the switch because a distinguisher runs Setup itself. Lemma 7 gives $D_0=1/(4\pi\beta)$, so $2R/\beta=56\pi(m'+\lambda)$, which gives $\delta_1$.

A far move erases the old certificate with the simulator and makes a new one. That is, $M_v$ runs Ver, inverts the simulator's circuit $`A_{\mathsf{td},l}`$ and requires zero, shifts $l$ by $v$, and runs the circuit for $l+v$. Put $`a_l=(I\otimes\langle 0|)A_{\mathsf{td},l}|0\rangle`$. On every key, $M_v$ acts on the certificate as $`|a_{l+v}\rangle\langle a_l|\Pi_V`$. On good keys this is $2\delta$-close to $`|P_{l+v}\rangle\langle P_l|`$. Put $`M'_v=M_{-v}`$. ∎

Part (b) needs a simulator, and in return rests on the scheme's own soundness and key modes. It uses only linearity over $`\mathbb{Z}_q`$, so it covers keys over rings and narrow keys, provided that they hide statistically. Its setup is trusted, since $\mathsf{td}$ both forges certificates and duplicates banknotes. For the same reason, it covers only schemes whose soundness under this Setup is computational.

## F. Proofs that coalesce give witness encryption

A clean and unlinkable move takes different certificates to one and the same quantum state. We say that they *coalesce*. Now leave commitments aside, and take any proof system in which an honest proof and a simulated one coalesce. It gives *witness encryption*, which [Garg, Gentry, Sahai and Waters](https://eprint.iacr.org/2013/258) introduced: a way to encrypt to a statement, so that any witness decrypts, and nobody can decrypt if the statement is false.

The simplest case shows why. Suppose that the simulator computes one accepted proof $p$ for each statement, and that a prover with a witness computes the very same $p$. To encrypt a bit, run the setup, simulate $p$, and send the reference string with the state $|0\rangle|0\rangle\pm|1\rangle|p\rangle$, whose sign is the bit. Whoever has a witness can compute $p$, erase it and read the sign. Conversely, whoever can read the sign can turn one branch into the other, and so can make $p$ from nothing. For a false statement, that is a forgery.

In general, let $(\mathsf{crs},\mathsf{td})$ be an efficiently samplable setup, and $\mathcal{R}$ an NP relation. Let $\Pi$ project on the proofs that $\mathsf{Check}(\mathsf{crs},x,\cdot)$ accepts, in a proof register. Efficient unitaries $U_a$ act on that register and a workspace. Think of $a$ as a proof, and of $U_a$ as rerandomizing it coherently. A simulator draws $a$ from $(\mathsf{td},x)$, and runs on every statement $x$, true or false. A prover draws $a'$ from $(\mathsf{crs},x,w)$. For a distribution $D$ that depends on $(\mathsf{crs},x)$, put

```math
\alpha=\mathbb{E}\,\mathrm{Re}\langle 0|U_{a'}^{*}\Pi U_a|0\rangle,\qquad\mathcal{A}=\mathbb{E}_{\mathsf{crs}}\Vert\Pi\,\mathbb{E}_{o\sim D}U_o|0\rangle\Vert^2.
```

So $\alpha$ is the overlap, on accepted proofs, between the prover's state and the simulator's. And $\mathcal{A}$ is the same overlap between two independent draws from $D$.

**Theorem 3 (coalescence).** (a) Suppose that $\alpha\ge\alpha_0>0$ for every $(x,w)\in\mathcal{R}$. Suppose also that for every false $x$, an attacker with quantum advice finds an accepted proof from $\mathsf{crs}$ with probability at most $\varepsilon_s$. Then one can encrypt to statements of $\mathcal{R}$ so that a quantum ciphertext of $n_c$ copies, each with a fresh setup, has decryption error at most $e^{-n_c\alpha_0^2/2}$, and for a false statement gives an attacker advantage at most $n_c\sqrt{\varepsilon_s}$.

(b) Let $o\sim D$. Suppose that $(\mathsf{crs},a')$ is statistically $\varepsilon$-close to $(\mathsf{crs},o)$, and that $(\mathsf{crs},a)$ is computationally $`\varepsilon_{ZK}`$-close to it, for quantum tests that hold $(x,w)$. Then $`\alpha\ge\mathcal{A}-2\varepsilon-2\varepsilon_{ZK}`$.

(c) Let $x$ be sampled with two witnesses $w_0$ and $w_1$, for each of which the prover has the statistical $\varepsilon$-closeness of (b). Let the reference string have a second mode, $\varepsilon_m$-indistinguishable from the first given $(x,w_0,w_1)$, that gives each accepted proof a color. Suppose that in this mode, a holder of $w_i$ alone outputs an accepted proof of a color other than $i$ with probability at most $\varepsilon_x$. Then $`\mathbb{E}_x\mathcal{A}\le 2\sqrt{\varepsilon_x}+2\varepsilon_m+4\varepsilon`$.

In (a), $n_c=2\lambda/\alpha_0^2$ copies bring the decryption error to $e^{-\lambda}$. So this is witness encryption when $\alpha_0\ge 1/\mathrm{poly}$ and $\varepsilon_s$ is negligible. Part (b) is for provers whose output hardly depends on the witness. It is then enough that honest proofs coalesce with each other, since zero knowledge brings the simulator along. In (c), think of a proof's color as the witness that an extractor would find in it.

In particular, suppose that there is one unit vector $P$, supported on accepted proofs, with $\Vert U_o|0\rangle-P\otimes|0\rangle\Vert\le\delta$ for every $o$ that $D$ can output. It may depend on $(\mathsf{crs},x)$. Then $\mathcal{A}\ge(1-\delta)^2$. With small errors, a sound scheme of this kind that meets (b) gives witness encryption, and cannot have an extraction mode as in (c).

*Proof.* (a) To encrypt a bit $\tau$, do the following for each copy. Draw a fresh $(\mathsf{crs},\mathsf{td})$ and $a$, and prepare $(|0\rangle|0\rangle+(-1)^{\tau}|1\rangle U_a|0\rangle)/\sqrt{2}$. Measure the projector $|0\rangle\langle 0|\otimes I+|1\rangle\langle 1|\otimes\Pi$. Send $\mathsf{crs}$ with the state if it passes, and with a failure symbol if not. With $\xi=|0\rangle|0\rangle$ and $\zeta=|1\rangle\Pi U_a|0\rangle$, the unnormalized state sent is $(\xi\pm\zeta)/\sqrt{2}$. Failure has probability $(1-\Vert\zeta\Vert^2)/2$, whatever $\tau$ is.

The decryptor applies $`U_{a'}^{*}`$ controlled on the first qubit, measures that qubit in the $\pm$ basis, and scores $\pm 1$. On a failure symbol it scores at random. The mean score is $(-1)^{\tau}\alpha$, and Hoeffding's bound applies to the sum.

For false $x$, change $\tau$ one copy at a time. The attacker, with its advice and the other copies, is a unitary $V$ independent of $a$, followed by a projector $P$. Then $`H=V^{*}(2P-1)V`$ is a Hermitian unitary, and the probability that this copy passes and the attacker outputs 1 is

```math
\tfrac{1}{4}\big(\Vert\xi\pm\zeta\Vert^2+\langle\xi\pm\zeta|H|\xi\pm\zeta\rangle\big).
```

The two signs differ by $\mathrm{Re}\langle\zeta|H|\xi\rangle$, which is at most $\Vert\Pi H\xi\Vert$ in size. A forger can make $H\xi$ without this copy's $\mathsf{td}$, by running the attacker once forward and once backward. It measures the proof register, and wins with probability $\Vert\Pi H\xi\Vert^2$. Jensen's inequality gives $\sqrt{\varepsilon_s}$ per copy.

(b) The score at $\tau=0$ is an efficient test, with mean $2\Pr[+1]-1$. Replace $a$ by $o$, letting the test draw $a'$ itself. Then replace $a'$ by an independent $o'$. The mean becomes $`\mathbb{E}\langle 0|U_{o'}^{*}\Pi U_o|0\rangle=\mathcal{A}`$.

(c) Let $`\psi_i=U_{o_i}|0\rangle`$, where the prover draws $o_i$ from $w_i$. As in (b), $`\mathbb{E}_x\mathcal{A}`$ is within $4\varepsilon+2\varepsilon_m$ of $`\mathbb{E}\,\mathrm{Re}\langle\psi_1|\Pi|\psi_0\rangle`$ in the second mode. Let $\Pi_0\le\Pi$ project on color 0. Then $|\langle\psi_1|\Pi|\psi_0\rangle|\le\Vert\Pi_0\psi_1\Vert+\Vert(\Pi-\Pi_0)\psi_0\Vert$, and each term has mean at most $\sqrt{\varepsilon_x}$. ∎

The fresh setup for each copy matters. In the simplest case above, measuring one copy reveals $p$ half the time, and $p$ would decrypt any other copy made under the same reference string.

## G. Linear checks with fixed matrices

The most natural lattice check is a linear equation with a bound on the norm. A scheme might also publish *hints*, known vectors in the kernel of the equation, so that anyone can add randomness to a certificate. For such checks we need no clean move, and a short walk is enough.

Take one step in each direction, and see how the certificate changes. Linearity then predicts a solution after any walk, and the real certificate differs from the prediction by a short vector in the kernel. If that vector is always a combination of the hints, we can project the hints away and see how far the certificate has walked, so it is linkable. The one exception is when the steps themselves are combinations of hints, and then the check does not notice the walk at all.

**Proposition 8 (linear checks).** Let $\mathsf{Ver}(l,p)$ check that $Up=U'l+u_0\bmod q$ and $|p|\le b$, where $U$, $U'$ and $u_0$ do not depend on $l$. Fix a key with the following properties, in the notation of Section E.

- $BS=(A;0)$, with $A$ onto $W$.
- A certificate $p_0$ valid at $c_0=l(0)$ is public, as are integer hints $`h_1,\ldots,h_{\kappa}`$ that are linearly independent modulo $q$ and satisfy $Uh_i=0\bmod q$.
- For every $|\rho|\le R_0+T$, where $T=\lceil 2\sqrt{m}R_0\rceil+1$, an efficient walk outputs a certificate valid at $l(A\rho)$.
- The walk is unlinkable, in this sense. There is a samplable distribution $\mu_0$ on $|\rho|\le R_0$ such that, for each $i\le m$, the certificates output under $\mu_0$ and under its shift $`\mu_0+T\mathbf{e}_i`$ are $\varepsilon$-close for efficient circuits. Here $`\mathbf{e}_i`$ is the $`i`$th unit vector.

Then an efficient algorithm does one of two things. Either it finds that $p_0$ is valid at every $l(c)$. Or, with probability at least $(1-\varepsilon)/2$, it outputs an integer vector $z$ outside the rational span of the hints, with

```math
Uz=0\bmod q,\qquad|z|\le 6b(1+\sqrt{m}R_0).
```

The first case gives a forgery. If it holds for a share $\pi_0$ of the keys of world 1, then (S) forces $\varepsilon_2\ge\varphi(\pi_0-\varepsilon_m)$. If the walk is unlinkable only on average over keys, for tests that are given the reference string and the hints, then $z$ is found with probability at least $(1-\pi_0-m\varepsilon)/2$.

*Proof.* Let $d_i$ be the walk's output at $`\rho=\mathbf{e}_i`$, minus $p_0$, and let $\Delta$ have the $d_i$ as its columns. Then $U\Delta=U'(A;0)$ and $|d_i|\le 2b$. Let $\mathrm{pr}$ be the orthogonal projection that kills the hints.

Suppose first that $`\mathrm{pr}\,\Delta=0`$. Then $a_0d_i=\sum a_jh_j$ with coprime integer coefficients. The hints are independent modulo $q$, so $q\nmid a_0$, and hence $Ud_i=0$. Since $A$ is onto, $U'(c;0)=0$ for all $c$, and $p_0$ is valid at every $l(c)$. Anyone can test for this, so it survives the switch to world 2. There a uniform $c$ lies outside $Y$ with probability at least $\varphi$.

Otherwise, let $i$ maximize $`x=|\mathrm{pr}\,d_i|`$, so that $x>0$. For an output $p$ at $\rho$, put $z=p-p_0-\Delta\rho$. Then $Uz=0$ and $`|z|\le 2b(1+|\rho|_1)`$, where $`|\rho|_1\le 3\sqrt{m}R_0+2`$ under either distribution. If $`\mathrm{pr}\,z=0`$, then $`|\mathrm{pr}(p-p_0)|=|\mathrm{pr}\,\Delta\rho|`$. This is at most $x\sqrt{m}R_0$ under $\mu_0$, and exceeds that under the shifted distribution. But comparing $|\mathrm{pr}(p-p_0)|$ with this threshold can have advantage at most $\varepsilon$. So the two probabilities that $`\mathrm{pr}\,z\ne 0`$ sum to at least $1-\varepsilon$, and the algorithm picks one of the two distributions at random.

For the average over keys, apply this for each fixed $i$ to the test that also computes $\Delta$ and asks that $i$ be the maximizer. These events have total probability at least $1-\pi_0$, and the $m$ advantages add. ∎

Finding a short kernel vector outside the span of some given ones is the $k$-SIS problem of [Boneh and Freeman](https://eprint.iacr.org/2010/453), and $z$ meets the three conditions of their Definition 4.1. They reduce SIS to $k$-SIS (their Theorem 4.2), with a loss in the norm that is exponential in the number of hints and so suits only a few. [Ling, Phan, Stehlé and Steinfeld](https://eprint.iacr.org/2014/494) improve it to a polynomial loss, in a reduction from LWE to $k$-LWE. So the second case contradicts the $k$-SIS assumption when $U$ is uniform, the hints are Gaussian, and the rest of the reference string can be sampled from them. For other setups, that such a $z$ is hard to find is a separate hypothesis. The proposition is vacuous once its norm bound reaches $q$, and says nothing about matrices that depend on the statement.

## H. What remains open

Must a publicly checkable post-quantum proof grow, if it is rerandomized without recursion? Conjecture 2 of [the open problems](../../13-open-problems.md) is one form of that question. Theorem 2 leaves several ways out, among them these.

- **Another kind of check.** The check may have a level for each hop, be secret or be timed. Or it may tolerate nearly everything, so that $\varphi$ is negligible.
- **A move that is not clean.** Its randomness may be unexplainable, its unlinkability only computational or only average-case, or its result dependent on the path. Or it may be clean only under binding keys.
- **Another kind of commitment.** The commitment may be nonlinear, or Setup may use a secret of the key. Or each hop may commit afresh, or use recursion.

Theorems 2 and 3 are implications, and we exhibit no scheme that is proved to meet their hypotheses. Does one meet those of Theorem 2 relative to oracles? A natural candidate takes $p=H(B,l)$, for a secret random function $H$. It publishes one valid pair, an oracle that checks pairs, and an oracle that moves a valid pair along a short $r$.

## I. Numbers

A [short script](../../code/zero-knowledge/lattice-certificate-lightning/figures.py) computes these figures. They concern keys and commitments; nothing here bounds the size of a certificate or the time that a move takes.

**How much the reduction loses.** To see this, we give Theorem 2(a) some error levels, with no running time attached. Take $\mu=\varepsilon_m=2^{-128}$ and $\varepsilon_2=2^{-127}$, with $\varphi=1/2$, $t=128$ and $\lambda=192$. Let the move be unlinkable up to statistical distance $2^{-128}$, with exactly explainable randomness. Lemmas 1 and 2 then give $\delta_T=2\sqrt{2\cdot 2^{-128}}=2^{-62.5}$. For $m\ge 2^9$ and $m'\le 2^{31}$, both $\nu$ and $\nu'$ are below $2^{-160}$.

If $\beta$ is large enough that $j_1=j_2=1$, we compute that a counterfeiter succeeds with probability below $2^{-106}$, against the $2^{-128}$ that we put in. With a smaller $\beta$, for which $j_2=1$ and $j_1\le 700$, the bound is below $2^{-90}$. In both cases the error of the move dominates, and the bound is about $2^{19}(j_1+j_2)^2$ times the distance $2^{-128}$. With the start states of Lemma 2, an honest banknote fails its first verification with probability below $2^{-53}$ in the first case and $2^{-44}$ in the second, and each further verification adds about as much.

These counts need a very large $\beta$. Let $nk$ and $n'k$ each be 0.26 MB, the estimate below for $\beta=1$, with $m$ and $m_1$ as small as the theorem allows. The count $j_1$ must then cover vectors of length $2^{49.3}$, so $j_1=1$ needs $\beta$ at least that large, and $j_1\le 700$ needs at least $2^{39.8}$. At $\beta=2\sqrt{m'}$, about $2^{12.8}$, we compute $j_1\approx 2^{37.5}$. The bound on counterfeiting is then about $2^{-34}$, that on failing a verification is about $2^{-16}$, and one verification runs $2tj_1\approx 2^{45.5}$ moves. At $\beta=\sqrt{m'}$ the count doubles, and the bound on counterfeiting is about $2^{-32}$. For smaller $\beta$, our count is $j_1\approx 2^{61}$, so $\eta>1$ and the bound says nothing.

The scheme would be huge. The key of part (a) has $Nm'k\ge 2(Nk)^2$ bits, which is terabytes for a commitment of a megabyte. And by Section C, these error levels need a modulus far above $\beta$ times the noise of the planted key.

**How large the walk makes a commitment.** Suppose that a certificate never wears out, that $Z\subset(-q/4,q/4)$, and that $\beta=1$. For $g$ bits of security, Proposition 4 forces a ratio of about $2^g$ between the modulus and the noise. At such a ratio, a dual vector of norm about $2^g$ tells the key modes apart, by the standard distinguishing attack on LWE that [Albrecht, Player and Scott](https://eprint.iacr.org/2015/046) survey. Lattice reduction with root Hermite factor $\delta_H$ reaches that norm when $2\sqrt{Nk\log_2\delta_H}=g$. This fixes the size $Nk$ of a commitment, whatever $k$ is.

We take BKZ block size 638, that of the SIS problem of ML-DSA-65, for which $\delta_H=1.00286$ ([conventions](../../conventions.md#lattices)). A commitment then has $`60.8\,g^2`$ bits. The core-SVP cost of this block size is $2^{186}$ classically and $2^{169}$ quantumly. To make the walk as costly, we estimate that a commitment takes 0.26 MB at $g=186$, or 0.22 MB at $g=169$, against 32 bytes for a commitment in Tachyon. The planted key of Theorem 2(a) rests on two LWE instances, in dimensions $n-1$ and $n'$, and the walk forces this ratio on both. There the estimate at least doubles, to 0.53 or 0.43 MB.

These are estimates from one formula, rather than lower bounds. The size scales as $1/\log_2\delta_H$. Counting the walk's cost in gates instead of moves lowers it, and a larger $\beta$ raises it.

## Related work

The mint is Construction 6.6 of [Zhandry](https://eprint.iacr.org/2023/1097), which makes Fourier states when only short steps can be computed. The far move appears in the proof of Theorem 4.12 of the same paper, in a generic model, and its proofs in the standard model (Theorems 5.9 and 6.10) rest on knowledge assumptions. Here a switch between key modes lets the argument run in the standard model without one.

Section 7 of that paper lets the group act on quantum states, as our moves act on the $`P_{l,g}`$, and builds such an action from LWE. The resulting money is a folklore lattice scheme in the Fourier domain, and it fails because recognizing the states is as hard as decision LWE. (Move) supplies such a test, since on good keys a move along $r=0$ is $\delta_T$-close to the projector on the span of the $`P_{l,g}`$.

[Liu, Montgomery and Zhandry](https://eprint.iacr.org/2022/1620) build lightning from walks that preserve an invariant, under a knowledge assumption. One of their candidates uses functional encryption with an invertible rerandomization (their Appendix D), much as in Lemma 3. In form, Theorem 2 follows the win-win results of [Zhandry](https://eprint.iacr.org/2017/1080): a collision-resistant hash, for example, either is collapsing or yields lightning.

Three papers give a sense of how far money and lightning lie from standard lattice assumptions. Liu, Montgomery and Zhandry also prove that a natural class of lattice schemes cannot be secure. [Zhandry](https://eprint.iacr.org/2025/325) gives a black-box barrier to building money from evasive obfuscation. And [Shmueli and Zhandry](https://eprint.iacr.org/2025/486) obtain lightning in the standard model, using subexponentially secure indistinguishability obfuscation as well as LWE.

[Aaronson, Atia and Susskind](https://arxiv.org/abs/2009.07450) show that whoever can read the sign between two orthogonal states can swap them. So Theorem 3 hides a bit in the sign between two states that are hard to swap. In this it follows the quantum public-key encryption of [Hhan, Morimae and Yamakawa](https://eprint.iacr.org/2022/1375), of [Kitagawa, Morimae, Nishimaki and Yamakawa](https://eprint.iacr.org/2023/490), and of [Malavolta and Walter](https://eprint.iacr.org/2023/500). Its classical relatives get witness encryption from arguments whose prover is predictable ([Faonio, Nielsen and Venturi](https://eprint.iacr.org/2015/740)), or from zero-knowledge arguments whose prover is deterministic ([Bitansky and Choudhuri](https://eprint.iacr.org/2020/1160)) or says very little ([Liu, Mazor and Pass](https://eprint.iacr.org/2024/1932)).

Elsewhere in these notes, Theorem 1 of [the four limits on rerandomizing](lattice-rerandomisation-growth.md) treats lattice proofs that do grow, with a level for each hop. Proofs whose hash is only an oracle meet [barriers of their own](rerandomising-proof-barriers.md).

## Appendix: proof of Lemma 5

*Proof.* We need one tail bound. For $s\ge 7$ and real $u$, Poisson summation gives $f_s(\mathbb{Z}+u)\in s(1\pm 10^{-4})$, where $f_s$ of a set is the sum over its points. For $|x|\ge a$ we have $`f_s(x)\le e^{-7\pi a^2/(8s^2)}f_{s\sqrt{8}}(x)`$. So

```math
f_s(\{x\in\mathbb{Z}^m+u:|x|\ge a\})\le e^{-7\pi a^2/(8s^2)}(1.001\sqrt{8}\,s)^m.\qquad(\ast)
```

Let $`h(\rho)=f_{\sigma}(\rho)e(\langle\theta,\rho\rangle)`$ on $\mathbb{Z}^m$. Just before the Fourier transform, the register holds $h_R$, the restriction of $h$ to the ball of radius $R$. We first compare it with the periodization $`\tilde{h}(x)=\sum_{\kappa}h(x+L\kappa)`$ on the box $[-L/2,L/2)^m$, and then bound the tail of the transform of $\tilde{h}$. We use that $\sigma/\sqrt{2}\ge 7$, that $`|h|^2=f_{\sigma/\sqrt{2}}`$, and that $L\ge 49(m+\lambda)$.

*The comparison.* By $(\ast)$ with $a^2/s^2=2(m+\lambda)$, we have $\Vert h-h_R\Vert^2\le e^{-4.4m-5.4\lambda}\Vert h\Vert^2$. The norm of $h$ on the box shifted by $L\kappa$ is a product $`\prod_ia_{\kappa_i}`$ over the coordinates. Here $a_0\ge 1$, and for $\kappa\ne 0$ we have $`a_{\kappa}\le\sqrt{L}\,e^{-\pi L(|\kappa|-1/2)^2}`$, since $L^2/\sigma^2\ge L$. So $`\sum_{\kappa\ne 0}a_{\kappa}\le e^{-L/2}`$, and the shifted boxes contribute at most

```math
\big((1+e^{-L/2})^m-1\big)a_0^m\le 2me^{-24(m+\lambda)}\Vert h\Vert.
```

Hence $\Vert\tilde{h}-h_R\Vert\le 1.1e^{-2.2m-2.7\lambda}\Vert h_R\Vert$, and the normalized vectors differ by at most twice that factor.

*The tail.* Put $s=L/\sigma\ge\sigma$. By Poisson summation, the transform of $\tilde{h}$ at $b$ is proportional to $f_s(x+L\mathbb{Z}^m)$, where $x$ is the representative of $b-L\theta$ in the box. In one coordinate, $f_s(x+L\kappa)/f_s(x)$ is at most $e^{-\pi\sigma^2\kappa^2}$ if $x\kappa\ge 0$, and at most $e^{-\pi\sigma^2|\kappa|(|\kappa|-1)}$ otherwise. So $f_s(x)\le f_s(x+L\mathbb{Z})\le 2.01f_s(x)$.

Put $s'=s/\sqrt{2}$. By $(\ast)$, the squared mass beyond $E$ is at most $4.05^me^{-7\pi(m+\lambda)/4}(1.001\sqrt{8}s')^m$. The total is at least $(0.999s')^m$, by $(\ast)$ in dimension one with $a=L/2$, where $a^2/s^{\prime 2}=\sigma^2/2\ge 49$. The ratio is at most $e^{-3m-5\lambda}$, since $5.49-1.40-1.04-0.01>3$. Adding its square root to the error of the comparison gives $\nu$. ∎
