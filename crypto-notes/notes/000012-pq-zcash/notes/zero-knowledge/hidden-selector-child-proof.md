# Hiding which circuit a proof ran, and whether it verified another proof

A zero-knowledge proof hides its witness but not its circuit. That matters once signatures are verified inside the proof. An account with a different signature scheme needs a different circuit, and an account with many signers needs a larger one, so both stand out. With curves, the signers of a [shared account](../../goals.md#r12) combine their shares into one ordinary signature. As we read [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, it has a single scheme, so their payments [look like everyone else's](../../goals.md#r13).

Here we make one hash-based proof stand for any of $2^{\ell}$ public circuits, without showing which, for $24\ell$ more bytes. We call the circuits the *members* of a *family*, and the $\ell$ secret bits that choose among them the *selector*. The same technique lets one member verify another proof, its *child*, without showing that there was one. We build on [our BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md), called the *base protocol* below.

## The idea

In the base protocol the prover commits to a witness $W$, and random challenges reduce all the constraints to one linear claim about it. The rest of the protocol can check any linear claim on committed values, provided that the verifier knows the weights. Among circuits with the same dimensions and layout, the verifier's checks differ only in those weights, which depend on the circuit linearly.

Take two circuits, $C_0$ and $C_1$, and let the prover commit to a selector bit $\mathsf{s}$. Write $\mathsf{Y}(0)$ and $\mathsf{Y}(1)$ for the sums of $W$ under the two circuits' weights. The verifier needs to check a claim about $\mathsf{Y}(\mathsf{s})$, but must not learn which weights to use.

So it uses neither. It draws a random field element $\gamma$ and takes the weights of the mixture $(1+\gamma)C_0+\gamma C_1$. (Our fields are binary, so plus is also minus.) The sum under these weights, $\mathsf{Y}(\gamma)$, lies on the line through $\mathsf{Y}(0)$ and $\mathsf{Y}(1)$. If that line has slope $\mathsf{d}$, then

```math
\mathsf{Y}(\mathsf{s})=\mathsf{Y}(\gamma)+(\gamma+\mathsf{s})\,\mathsf{d}.
```

Suppose that the prover sends $\mathsf{d}$ before $\gamma$ is drawn. The right side is then linear in the committed $W$ and $\mathsf{s}$, with public weights, so the verifier can check the claim on it instead. Lying about the slope hardly helps. The error in the new claim is a line in $\gamma$ that equals the original error at $\gamma=\mathsf{s}$, so a false claim becomes true for at most one $\gamma$.

But $\mathsf{d}$ depends on the witness, and would leak. So the prover also commits to a random pad $\mathsf{p}$, and sends $\mathsf{m}=\mathsf{d}+\mathsf{p}$ instead. The correction becomes

```math
(\gamma+\mathsf{s})(\mathsf{m}+\mathsf{p})=\gamma\mathsf{m}+\gamma\mathsf{p}+\mathsf{m}\mathsf{s}+\mathsf{s}\mathsf{p}.
```

Only the last term multiplies two secrets, and the prover knows it from the start, so it commits to $\mathsf{u}=\mathsf{s}\mathsf{p}$ as well. Everything is linear again, and the only new message is the uniformly random $\mathsf{m}$. A larger family takes one such round for each selector bit. The full construction, in Section C, also scales the correction by a random factor, so that a wrong $\mathsf{u}$ cannot be chosen to cancel an error.

### A child that does not show

A circuit that verifies a child proof leaves one job undone, because evaluating the child's constraint matrices would cost too much. It outputs an *accumulator*: a claim $\mathsf{y}=\mathcal{P}(\mathsf{r})$ about a public multilinear polynomial $\mathcal{P}$ that encodes those matrices. Ordinarily this claim is published for someone else to check. But it is a function of the child, so anyone who has seen the child could recognize it.

The rounds above never used that $\mathsf{s}$ is a bit. They move any multilinear function from a committed point to a public random one. So the prover can keep $\mathsf{r}$ and $\mathsf{y}$ in its witness and run one round for each coordinate of $\mathsf{r}$, after which the verifier evaluates $\mathcal{P}$ at a fresh random point. We call this check the *gate* (Section G). A member without a child passes the gate with the pair $(0,\mathcal{P}(0))$, so every proof has the same format. These proofs can still be aggregated by *merge proofs*, which verify other proofs (Sections F and G).

## What we prove

Our application is [the cell design](../systems/cell-design.md), which builds each transaction from identical *cells*. A cell has one proof and two *actions*, each of which can spend a note, create a note and check one signature. An account's *policy* names a signature scheme, a threshold $t$ and the root of a Merkle tree of keys. To spend, it needs $t$ *approvals*, by which we mean signatures under keys at distinct leaves of that tree.

Section H uses the selector to let each of a cell's two actions use either of two schemes, which makes four members and $\ell=2$. A threshold above 2 ordinarily takes more cells, and the number of cells is public. Section I uses a child to fit any threshold up to 15 into one cell. There the signatures are verified in a separate proof. A second proof verifies that one, and this *certificate* is the cell's child. A bit in each policy says whether the account opts in to this. Other accounts have their signatures checked *inline*, in the cell's own circuit.

The theorem uses a few parameters of the base protocol. Challenges come from a field of $q=2^{192}$ elements. A round's *error* bounds the probability that its challenge rescues a cheating prover, and $\varepsilon$ is the largest such error. The commitment leaves at most $L_0$ candidate witnesses. It has $n_0$ Merkle leaves, each salted with $n_s$ words of 64 bits. An *attempt* is one run of the prover, which very rarely aborts.

**Theorem (hidden selector and hidden child).** Let the circuits and their verifiers meet conditions (D1) to (D6) of Sections B, F, G and I. Let the degree $e$ of step 4 in Section A satisfy $e+3\le 2^{31}$; our parameters have $e=8$.

1. *Knowledge soundness.* Model the hash calls that make the trees and challenges of the proofs to be extracted as a random oracle, and let the members make no call in that domain. A member may verify a proof of a further shape, whose calls lie outside the domain. This part does not extract from such a child. From a proof accepted by the full verifier, which evaluates the public matrices itself, one can extract a member and a valid witness for it, in which the gate's claim, if there is one, is true. Each added round has error $L_0/q$, the error of one existing round grows by at most $3L_0/q$, and $\varepsilon$ is unchanged. So the base protocol's bounds stand: extraction fails with probability at most $Q\varepsilon+Q^2/2^{257}$ for a classical attacker, and $10Q^2(\varepsilon+Q/2^{256})+2k_V/2^{256}$ for a quantum one. Here $Q$ counts the attacker's queries, plus the verifier's $k_V$ queries once in the classical case and twice in the quantum case.
2. *Privacy.* Let the prover use true randomness, and let the hash be any function allowed by Fact 4 of Section A. An attacker adaptively chooses $N$ statements, each with two valid witnesses, for any members, that pass the gate if there is one. It sees one attempt for each statement. Even with unlimited computation, it tells attempts on the first witnesses from attempts on the second with advantage at most $\sqrt{2Nn_02^{256-64n_s}}$.
3. *Thresholds.* In the family of Section I, let the circuits be correct, meaning that their constraints express the stated relations. For every cell of a transaction, take a valid witness for the statement that a validator computes, which passes the gate. Then each action's policy has its $t\le 15$ approvals, inline or in the witness extracted from the proof that a certificate verifies, unless one of four things happens: a cell's witness uses the trapdoor described below, and so contains a preimage of zero under the reserved call; an extraction fails; an accumulation turns a false claim into a true one; or a hash collides. Balance, and the policies that have not opted in, are checked inline: they depend on no child, and only such a preimage or a collision can break them. Conversely, let an account that has opted in make a valid payment through the two actions of one cell, under one message. Then $t$ approvals give a valid witness for that cell, unless a prover of the certificate aborts.

For the base protocol's main parameters, the bound in part 2 is $2^{-118.7}$ at $N=1$ and $2^{-98.7}$ at $N=2^{40}$. With *seeded* randomness, expanded from a short secret, privacy is computational instead (Corollary 3).

Part 2 compares two witnesses of one statement. But a cell's statement binds its policy, so an honest statement has witnesses for only one scheme and threshold. To have something to compare with, we use the base protocol's [simulation trapdoor](../../08-zero-knowledge.md), the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). A *trapdoor branch* of the circuit accepts any statement, given a witness for some other statement and a preimage of zero under a reserved hash call. Nobody generates this secret, since the target is a public constant. Whoever found a preimage could forge proofs, so soundness needs free-start preimage resistance, in which the attacker also chooses the chaining value.

For privacy we assume that a preimage exists. A non-uniform simulator that is handed one proves every statement from one dummy payment, with member 0, and by part 2 its proofs look like everyone else's. So, up to that bound, a proof can be simulated from its statement alone, and shows no more of the scheme or the threshold than the statement does. With seeded randomness Corollary 3 sums that bound over builds and families, and adds twice the advantage against the function that expands the seed, for a distinguisher that is handed the preimage too. A replayed seed also shows which inputs repeat.

Part 1 gives the cell's own witness, with a bound. Part 3 goes two levels of recursion further down, to the signatures, and lists what could fail on the way. A circuit that computes the challenge hash of its child [leaves the random-oracle model](../../07-recursion.md), so for those two levels we make the base protocol's assumption on merge proofs: an efficient prover has an efficient extractor under which failed extractions and accumulations have negligible probability. Every user relies on that assumption for more relations than before, since everyone proves the same family.

## What it costs

The protocol itself adds little. Each selector bit takes one field element, 24 bytes, and one of the verifier's *hash calls* (a BLAKE3 compression). The gate of Section I has 43 such rounds, or 1,032 bytes. The real price is that everyone's proof must have room for the largest member, and that the verifier reads the matrices of all the members.

The table compares the selector and the child with the obvious alternative, which is to put everything inline. All lines are [measured](../../code/zero-knowledge/hidden-selector-child-proof/prototype/bench.out) on [our prototype](../../code/zero-knowledge/hidden-selector-child-proof/), which proves cells with seeded randomness and with the base protocol, the one that the theorems cover. Times are ratios of medians against the ordinary cell in the first line, which takes 123 ms to prove and 2.7 ms to verify on one core of a Xeon 8488C. A range spans the members. Section J gives the shapes.

| Cell | Hash calls in the circuit | Proving time | Proof size | Verification time | Verifier's hash calls |
| --- | --- | --- | --- | --- | --- |
| One scheme, $t\le 2$ | 634 | ×1 | 68.3 kB | ×1 | 1,161 |
| Two schemes, both inline | 982 | ×1.23 | 76.1 kB | ×1.3 | 1,292 |
| **Two schemes, hidden selector** | 450–634, by member | ×1.00 | 68.4 kB | ×1.2 | 1,163 |
| Four signatures inline, $t\le 4$ | 1,176 | ×1.30 | 78.3 kB | ×1.4 | 1,326 |
| Sixteen inline, sharing one matrix | 4,428 | ×3.96 | 102.7 kB | ×1.2 | 1,778 |
| **One scheme, hidden child,** $t\le 15$ | 634 or 1,217, by member | ×1.36–1.42 | 81.4 kB | ×2.6 | 1,405 |
| **Two schemes and hidden child** | 450–1,274, by member | ×1.36–1.46 | 81.8 kB | ×3.0 | 1,412 |

The proofs are at [profile P1](../../conventions.md), with round errors of at most $2^{-128}$ and 256-bit keys and digests. The cells use the cell design's keyed-data mode, which puts data in BLAKE3's key input. The two schemes are both ours: the cell design's preimage-proof signature, and [the line signature](../signing/aes-line-signatures.md), whose AES-128 key and 192-bit labels are shorter than that profile asks.

With two schemes, the selector makes the second one nearly free. Against both verifiers inline it saves nearly a fifth of the proving time and a tenth of the bytes, though hardly any verification time. A 16-to-1 merge of its cells takes 3% longer to prove than one of ordinary cells, against 15% for both verifiers inline.

A cell with room for a child costs everyone 4–10% more proving time and 4% more bytes than a cell with four inline signatures, and takes almost twice as long to verify. Four inline signatures need no gate, so what the child buys is the range $5\le t\le 15$, and sixteen inline checks, which also cover it, make every cell nearly three times as slow to prove as the child does. An account that uses the child must also make the certificate, which takes 1.4 s and 345 MB of memory. The certificate's 63.6 kB stay off chain.

Allowing a child makes everyone's cells costlier to aggregate. A 16-to-1 merge proof has 21% more hash calls and takes 37% longer to make, against 14% and 18% for four inline signatures, and 53% and 59% for sixteen.

## Where it stops

We hide the circuit in the proof, and that is less than privacy on a ledger, which remains open. Part 2 says nothing about what a statement reveals. An address shows its signature scheme. The number of cells still shows, so an account with a large threshold that has not opted in can stand out, as can a payment from several accounts. Inputs from the transparent pool, Zcash's public coins, show. So does the time taken to prove, and padding it to the typical time of the slower member does not hide the use of a child (Section I).

Members share the fixed bit constraints that compute BLAKE3, and differ only in their wiring and field arithmetic. This leaves out a member that verifies ML-DSA with bit constraints of its own. The theorems and measurements are for the base protocol, while the cell design proves its cells with a shorter variant of it (Section J).

The child also asks something of the whole system. Policies must have the opt-in bit from genesis. No outside party can inspect a child. And the gate leaves one more claim that every verifier must check or pass on: skipping it anywhere would allow inflation in our design (Section G).

## Related work

Committing to the bits of a secret index is the idea behind the one-out-of-many proofs of [Groth and Kohlweiss](https://eprint.iacr.org/2014/764), and our selector is that idea in sumcheck form. The gate does for a multilinear polynomial what [Bayer and Groth](https://eprint.iacr.org/2015/195) and [Bootle and Groth](https://eprint.iacr.org/2018/045) do for a univariate one, which is to evaluate it at a committed point. Our page on [unlinkable re-proofs](unlinkable-reproofs.md) takes another route, and masks the accumulator's point.

Proofs of disjunctions go back to [Cramer, Damgård and Schoenmakers](https://doi.org/10.1007/3-540-48658-5_19). [Heath and Kolesnikov](https://eprint.iacr.org/2020/136) cut the communication to that of the longest branch, with garbled circuits. [Baum, Malozemoff, Rosen and Scholl](https://eprint.iacr.org/2020/1410) do so for VOLE-based proofs, and pay an added term logarithmic in the number of branches, as our selector does. Also in interactive proofs, [Yang et al.](https://eprint.iacr.org/2023/1257) reduce each branch to one linear check on a shared witness, and [Hazay et al.](https://eprint.iacr.org/2024/1427) choose among the branches with committed index bits, paying such a term in a constant number of rounds. Hazay et al. note that the VOLE-in-the-head compiler of [Baum et al.](https://eprint.iacr.org/2023/996) makes proofs like theirs non-interactive. The size of such proofs stays linear in one branch.

[Choudhuri et al.](https://eprint.iacr.org/2023/902), [Di, Xia, Nguyen and Tyagi](https://eprint.iacr.org/2023/974) and [Goel, Hall-Andersen, Kaptchuk and Spooner](https://eprint.iacr.org/2022/1419) spare the prover the full cost of the branches that it does not run. [Kothapalli and Setty](https://eprint.iacr.org/2022/1758), [Zheng, Gao, Guo and Xiao](https://eprint.iacr.org/2023/1579) and [Arun and Setty](https://eprint.iacr.org/2024/1605) do so with folding. [Bowe et al.](https://eprint.iacr.org/2018/962) and [Xiong et al.](https://eprint.iacr.org/2022/802) hide which function a transaction ran. [Khaburzaniya, Chalkias, Lewi and Malvai](https://eprint.iacr.org/2021/1048) make a threshold signature by verifying hash-based signatures in a STARK, much as our certificate does. [Boneh and Komlo](https://eprint.iacr.org/2022/1636) keep a threshold private, and [Chalkias et al.](https://eprint.iacr.org/2025/921) a whole policy, even one that mixes signature schemes.

## A. The base protocol

This section restates [the base protocol](../short-proofs/blake3-leaf-proof.md) as far as our proofs need it. The construction uses mainly the linear claim at the end of step 4. The details of the masks are there for the privacy proof in Section E.

**Fields.** A *word* is an element $\omega$ of $K=\mathrm{GF}(2^{64})$, and its bit $`\omega_{(i)}`$ is its coefficient of $X^i$ in a fixed power basis. The field $F=K[y]/(y^3+y+1)$ has $q=2^{192}$ elements. Put $\mathrm{eq}(r,z)=\prod_b(1+r_b+z_b)$, reading an integer as its bits, so that $\sum_z\mathrm{eq}(r,z)=1$ over the Boolean cube. A tilde marks a multilinear extension. The Reed–Solomon encoding of a vector $f$ is $\mathrm{Enc}(f)[x]=\sum_pf[p]\chi_p(\omega_x)$ for $`x<n_0`$, where the $\omega_x\in K$ are distinct and $`\chi_p\in\mathbb{F}_2[Y]`$ is monic of degree $p$.

**The witness.** The witness is a table of words $W[\eta,p]$, with $2^{k_0}$ rows $\eta$ and $2^{m_0}$ positions $p$, which is zero for $\eta\ge n_r$ or $p\ge N_0$. It is also read as $2^{\nu}$ *blocks* of 256 words, so $m_0=\nu+8-k_0$. The positions $`p<256`$ hold random masks, and we call them the *zone*. It is split into $I_q=[0,64)$, $I_m=[64,96)$, $`p^{*}=96`$ and $I_p=[97,256)$, and one row $`\eta^{*}<n_r`$ is singled out. The vector $`z_{\beta}\in\mathbb{F}_2^{2^{14}}`$ holds the bits of block $\beta$, with those in the zone set to zero.

**Circuits.** A *linear form* is a map $W\mapsto\langle W,\omega\rangle\in F$, with weights $\omega$ in $F$ that vanish on the zone. A *circuit* $C$ is a list of tables of linear forms. It has $n_a\ge 1$ *lanes* of product constraints, each with three tables $a_l,b_l,c_l$, and $n_b$ tables $`\mathsf{L}_j`$ of linear constraints. The table $W$ is *valid for $C$* and the statement $`\mathsf{x}=(1,\mathsf{x}_1,\ldots,\mathsf{x}_7)\in K^8`$ if four conditions hold.

- (bits) $`\mathsf{A}z_{\beta}\circ\mathsf{B}z_{\beta}=\mathsf{C}z_{\beta}`$ for all $\beta$, where $\circ$ is the entrywise product. These *block matrices* over $`\mathbb{F}_2`$ are fixed, and do not depend on $C$.
- (lanes) In a *plain* lane, such as lane 1, $a_l\circ b_l=c_l$ in $F^{2^{\nu+2}}$. A *dot* lane checks short inner products: its tables are indexed by $(i,\xi')$ with $`i<8`$, and for each $\xi'$ a fixed combination over $i$ of $(a_lb_l+c_l)(i,\xi')$ vanishes.
- (linear) $`\mathsf{L}_j=0`$ in $F^{2^{\nu+2}}$ for all $j$.
- (public) Eight fixed words $W_j^{\mathrm{pub}}$ off the zone equal the $`\mathsf{x}_j`$.

**Shapes.** A *shape* fixes everything but the linear forms. That is the integers $\nu,k_0,n_r,N_0,n_s,n_a,n_b$, the kinds of the lanes and their combinations, the positions of the public words, $`\eta^{*}`$ and the block matrices. It also fixes the codes: the first has length $n_0=t_02^{d_0}$, cut into $t_0\le 64$ equal *strata*, and the later ones serve steps 10 and 11. Circuits of one shape can be added and scaled, so they form a vector space over $F$. This is what gives a mixture of circuits its meaning.

**The steps.** Beside $W$, the prover commits to a random vector $G$ over $F$, on the positions below $N_0$. A *pad* is an entry of $G$ on $I_p$, used once. A *padded* value is sent as value plus pad. The verifier never learns the pad, and carries "sent value plus pad" symbolically as the message. Its running claim is therefore a formal expression $\Gamma=\theta+\langle G,\Xi\rangle+\langle W,\Omega\rangle$, of which it knows the constant $\theta$ and the weights $\Xi$ and $\Omega$. The named challenges are uniform in $F$.

Steps 0 to 4 reduce validity to one linear claim.

- **Step 0.** The prover draws $G$ and the zone of $W$ uniformly, and encodes them as symbols $`u_0[x]=((\mathrm{Enc}(W[\eta,\cdot])[x])_{\eta<n_r},\mathrm{Enc}(G)[x])`$. It commits to the leaves $`(\mathrm{salt}_x,u_0[x]+T\,\mathrm{salt}_x)`$, with random $`\mathrm{salt}_x\in K^{n_s}`$ and a fresh public Hankel matrix $T$. The challenge is $\varrho$. Put $\mu=\varrho^{2^{\nu+2}}$.
- **Steps 1 and 2.** A zerocheck, which is a sumcheck that a table of errors vanishes, tests (bits) and (lanes) with challenges $`z,\xi_0,\ldots,\xi_{\nu+7}`$. The prover sends padded values, which for a given circuit are functions of the challenges and of $W$ off the zone. The verifier updates $\Gamma$ from messages and challenges alone. The claim becomes $`\Gamma=\sum_{l=0}^{n_a}\mu^l(a_lb_l+c_l)`$. Here $a_l,b_l,c_l$ now denote the extensions at $`\xi_{\ge 6}`$ for a plain lane or $`\xi_{\ge 3}`$ for a dot lane, and $a_0,b_0,c_0$ are combinations of the $`\mathsf{A}z_{\beta},\mathsf{B}z_{\beta},\mathsf{C}z_{\beta}`$.
- **Step 3.** To mask the factors, the prover takes pads $`\dot{a}_l,\dot{b}_l`$ and sends the padded values $`\phi_1=\sum_l\mu^l(a_l\dot{b}_l+b_l\dot{a}_l)`$ and $`\phi_2=\sum_l\mu^l\dot{a}_l\dot{b}_l`$. The challenge is $\lambda_1$.
- **Step 4.** The prover sends $`a_l^{+}=a_l+\lambda_1\dot{a}_l`$ and $`b_l^{+}=b_l+\lambda_1\dot{b}_l`$. The challenge is $\alpha$.

Everything left to check is now linear. To finish step 4, put $e=2n_a+n_b+3$ and add these equations with the coefficients $1,\alpha,\ldots,\alpha^e$:

- $\Gamma+\sum_l\mu^lc_l+\lambda_1\phi_1+\lambda_1^2\phi_2=\sum_l\mu^la_l^{+}b_l^{+}$;
- the definitions of $a_0^{+}$ and $b_0^{+}$, and then of the other $a_l^{+}$ and $b_l^{+}$;
- $`\tilde{\mathsf{L}}_j(\xi_{\ge 6})=0`$ for each $j$;
- $`\sum_j\mathrm{eq}(\xi_{<3},j)(W_j^{\mathrm{pub}}+\mathsf{x}_j)=0`$.

Solving for $c_0+\alpha a_0+\alpha^2b_0$ gives the *linear claim*

```math
\langle\mathsf{M},\bar{z}\rangle=\theta+\langle G,\Xi\rangle+\langle W,\Omega^{\mathrm{pub}}\rangle+\langle W,\Omega^C\rangle.
```

On the left, $`\bar{z}=\sum_{\beta}\mathrm{eq}(\xi_{\ge 8},\beta)z_{\beta}`$, and $\mathsf{M}$ is a combination of the rows of $\alpha\mathsf{A}+\alpha^2\mathsf{B}+\mathsf{C}$ that is fixed by $z$ and $\xi$. The right side is the new $\Gamma$. In it, $\Omega^{\mathrm{pub}}$ weights the public words, and $\Omega^C$ collects the linear forms of the circuit.

Steps 5 to 11 check this claim against the commitment.

- **Step 5.** Fourteen padded sumcheck rounds on $\tilde{\mathsf{M}}\widetilde{\bar{z}}$, with challenges $r'$, end at $v_1=\tilde{\mathsf{M}}(r')$ and a claim on a vector $S\in F^{64}$. Its entries are weighted sums of bits of $W$ off the zone.
- **Steps 6 and 7.** These turn the claim on bits into a claim on words. The mask is $`O_i=\sum\varpi(\eta,p)W[\eta,p]_{(i)}`$, with weights $\varpi$ on $I_m$ that are functions of the challenges. The prover sends a padded value $\phi_3$ that reads $O$ and $`W[\eta^{*},p^{*}]`$, and the challenge is $\lambda_2$. It sends $S'=S+\lambda_2O$, and the challenge is a pair $(\sigma',\sigma'')$. The claim becomes $\langle W,\Omega\rangle=\theta+\langle G,\Xi\rangle$. Here $\Omega$ is $`\prod_ir'_i`$ times the weights on $W$ that entered step 5, plus a function of the challenges. That function vanishes on $I_q\cup I_p$, and its only entry at $`p^{*}`$ is $v_1\lambda_2$, in row $`\eta^{*}`$.
- **Step 8.** The rows are folded into one by $k_0$ padded sumcheck rounds on $\tilde{W}\tilde{\Omega}$, with challenges $r''$. With $`f_W=\sum_{\eta}\mathrm{eq}(r'',\eta)W[\eta,\cdot]`$, and $\Omega'$ folded likewise, the claim is $\langle f_W,\Omega'\rangle=\theta+\langle G,\Xi\rangle$.
- **Step 9.** Now $G$ masks the folded row. The prover sends $e_0=\langle f_W,\Xi\rangle$ and $e_2=\langle G,\Omega'\rangle$, and the challenge is $\lambda_3$. Put $f_1=f_W+\lambda_3G$, $\Omega_1=\lambda_3\Omega'+\Xi$ and $\Gamma=e_0+\lambda_3\theta+\lambda_3^2e_2$.
- **Steps 10 and 11.** A code-switching proof shows that $\langle f_1,\Omega_1\rangle=\Gamma$ and that $f_1$ is consistent with $u_0$, which is opened once, at one index per stratum. This proof is a deterministic function of $f_1$ and the transcript. Its folding challenges form $\rho\in F^{m_0}$.

The prover refuses an invalid witness, and outputs nothing if its proof does not verify. It also aborts unless the challenges are *good*, which ensures that every mask does its job. This means that $\varrho,\lambda_1,\lambda_2,\lambda_3,v_1$ and $`\mathrm{eq}(r'',\eta^{*})`$ are nonzero, that the $\varpi(\eta,p)$ with $`\eta<n_r`$ span $F$ over $`\mathbb{F}_2`$, and that the $\mathrm{eq}(r'',\eta)$ with $`\eta<16\le n_r`$ span $F$ over $K$.

**Observation 0 (where the circuit enters).** Through step 4, the verifier reads $C$ only in $\Omega^C$. For fixed challenges the map $C\mapsto\Omega^C$ is $F$-linear, and $\Omega^C$ is zero at every word that no linear form of $C$ reads.

*Proof.* In steps 0 to 3 the verifier reads no linear form. In step 4, $\Omega^C$ is the sum of the forms' weight vectors, each multiplied by a power of $\alpha$ or $\mu$ and an $\mathrm{eq}$ factor in $\xi$. $\square$

**Compilation.** So far this is an interactive oracle proof. Merkle trees and Fiat–Shamir make it non-interactive. Each hash call for a leaf, a tree or the transcript is one BLAKE3 compression with its own *tweak*, a label that names the shape and the call's place in the proof. The first call of the transcript takes $\mathsf{x}$ and a *circuit key*, a digest that identifies the circuit. For soundness we assume that these calls, key input included, [act as a random oracle](../systems/hash-modes.md), and that the circuit being proved makes no call on their tweaks. The *reading* of a call is what an extractor finds by following the hash outputs in its input back through the log of queries.

### Four facts about it

Soundness is argued round by round. A protocol has *round errors* $(\varepsilon_i)$ if each transcript prefix that ends in the prover's $i$-th message has a set of *bad* challenges of density at most $\varepsilon_i$, and a deterministic extractor returns a valid table from every accepted transcript without bad challenges. We will insert our rounds after step 4, so we cut the proof of the base protocol's Theorem 1 at that point. Fact 1 is the first half, together with its Lemma 1, and Fact 2 is the second half.

**Fact 1 (up to the linear claim).** The oracle of step 0 fixes a set $\Lambda_0$ of at most $L_0$ *candidates* $(W,G)$, with $W$ over $K$ and zero where the shape says so. For one candidate and one circuit $C$, there is a predicate *live* after each challenge, which before $\varrho$ means "valid for $C$". For each of $\varrho,z,\xi_i,\lambda_1$, the number of values that turn non-live into live is at most $q/L_0$ times that round's error. If the candidate is non-live after $\lambda_1$, then the error $\mathcal{E}$ of the linear claim for $C$, the sum of its two sides, is a nonzero polynomial in $\alpha$ of degree at most $e$.

**Fact 2 (from the linear claim on).** Let steps 5 to 11 start from $\Gamma=\theta+\langle G,\Xi\rangle+\langle W,\Omega\rangle$, where $\theta,\Xi,\Omega$ are any functions of the transcript so far. Each later round has a bad set within the base protocol's error for that round, which for $(\sigma',\sigma'')$ is $2^{31}L_0/q$. If the verifier accepts and none of these challenges is bad, the extractor returns $(W,G)\in\Lambda_0$ with $\langle\mathsf{M},\bar{z}\rangle=\Gamma$.

The other two facts concern compilation. Fact 3 is the base protocol's Theorem 2, with its Lemmas 7 and 8, and the quantum half uses two results from [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270). Fact 4 is Theorem C.1 of [the page on unlinkable re-proofs](unlinkable-reproofs.md).

**Fact 3 (compilation keeps soundness).** Suppose that the key, the statement and the shape determine the interactive protocol and its relation, that the relation makes no call on the oracle's tweaks, and that all round errors of the listed shapes are at most $\varepsilon$. Suppose also that leaves, trees and roots are hashed as in the base protocol, and that each transcript call has a tweak of its own and takes the previous call's output as its key, so that the calls can be read back in order. Then the extraction error obeys the two bounds in part 1 of the main theorem. For $q_A$ queries by the attacker and $k_V$ by the verifier, $Q=q_A+k_V$ in the classical bound and $Q=q_A+2k_V$ in the quantum one.

**Fact 4 (compilation keeps privacy).** Let the prover use true randomness, let goodness be a predicate of the challenges alone, and suppose that:

- (U) each symbol $u_0[x]$ is uniform;
- (PWI) for each fixed vector of good challenges, the messages, together with $f_1$ and the opened symbols, have the same distribution for all witnesses of $\mathsf{x}$.

Take any hash functions whose leaf hashes output 256 bits and read neither $T$ nor the transcript. Let the Hankel matrix $T$ and the salts of step 0 be drawn uniformly and afresh for each attempt. Let all attempts on a statement use the same functions, with the least nonce in each proof of work, and let an attempt abort only on challenges that are not good or as a function of what it would reveal, as a missing nonce or a failed verification is. Then $N$ adaptive attempts are witness indistinguishable with advantage at most $\sqrt{2Nn_02^{256-64n_s}}$. The bound is statistical and holds for each fixed hash, so it covers unbounded and quantum attackers.

## B. Families and games

A *family* consists of a shape, an integer $\ell\ge 1$, a member $C_c$ of that shape for each $`c\in\{0,1\}^{\ell}`$, and $4\ell+3$ distinct reserved words. These lie off the zone, in rows below $n_r$ and positions below $N_0$. For each $`j<\ell`$, one word holds the selector coordinate $`\mathsf{s}_j(W)\in K`$, and three words, with weights $1,y,y^2$, hold the *selector pad* $`\mathsf{p}_j(W)\in F`$. The last three hold the *sum* $\mathsf{u}(W)\in F$ in the same way. All of these are linear forms.

For any $s\in F^{\ell}$, the mixture of the members at $s$ is the circuit

```math
C(s)=\sum_c\mathrm{eq}(s,c)\,C_c,
```

so that $C(c)=C_c$ on the cube. A table $W$ is *family-valid* for $\mathsf{x}$ if it is valid for $\mathsf{x}$ and the circuit $C(\mathsf{s}(W))$ that its own selector names.

The selector has to be forced onto the cube. If one member proves that a public word is 5 and another that it is 6, then mixtures of the two prove that it is anything at all. That is the purpose of the first of three conditions on a family. The second leaves the pads free to be random, and the third ties a proof to its family.

- (D1) For each $j$ there is an index $\xi^{(j)}$ at which $a_1$, $b_1$ and $c_1$ all equal the form $`\mathsf{s}_j`$, in every member.
- (D2) The words of the $`\mathsf{p}_j`$ and of $\mathsf{u}$ are not public words, their bits meet only zero columns of $\mathsf{A},\mathsf{B},\mathsf{C}$, and no linear form of any member reads them.
- (D3) The family has one *family key*, distinct from all other keys, which is a digest of the shape, $\ell$, the positions of the reserved words and all the members. The shape field of the tweak fixes $\ell$. Unused selector values repeat a member.

**Lemma 1 (the selector names a member).** $W$ is family-valid if and only if $c=\mathsf{s}(W)$ lies in $`\{0,1\}^{\ell}`$ and $W$ is valid for $C_c$. Family-validity does not depend on the words of $\mathsf{p}$ and $\mathsf{u}$.

*Proof.* The weights $\mathrm{eq}(s,c)$ sum to 1, so a constraint that all members share survives in every mixture. By (D1), then, every $C(s)$ has the constraints $`\mathsf{s}_j^2=\mathsf{s}_j`$. In a field these force $`\mathsf{s}_j\in\{0,1\}`$, and on the cube $C(\mathsf{s}(W))=C_c$. By (D2), no condition of validity reads the words of $\mathsf{p}$ and $\mathsf{u}$. $\square$

**The knowledge game.** A list of families and single circuits is fixed before the random oracle is drawn. The attacker outputs triples of a family or circuit, a statement and a proof. It wins if some triple is accepted although the extractor's table for it is not family-valid, or, for a single circuit, not valid. Classically, the extractor reads the log of queries. Against a quantum attacker it simulates the oracle with [Zhandry's](https://eprint.iacr.org/2018/276) compressed oracle, which keeps such a log in superposition, and measures it once, at the end.

**The circuit-indistinguishability game.** There is a secret bit $b$. The attacker adaptively submits triples $(\mathsf{x},W^0,W^1)$, where both tables are family-valid for $\mathsf{x}$ and may have any selectors. For each it receives the result of an attempt on $W^b$, up to $N$ attempts in all. Its advantage is the difference between its probabilities of outputting 1 for the two values of $b$.

## C. The construction

Let $c=\mathsf{s}(W)$. The prover runs the base protocol for its own member $C_c$, under the family key, with two changes. The verifier can follow without knowing $c$, because by Observation 0 it needs no circuit until it comes to $\Omega^C$.

**Step 0.** The prover also draws $`\mathsf{p}_0,\ldots,\mathsf{p}_{\ell-1}\in F`$ uniformly, sets $`\mathsf{u}=\sum_j\mathsf{s}_j\mathsf{p}_j`$, and writes them into $W$ before encoding it.

**Step 4b.** This new step follows the challenge $\alpha$. Put $`\kappa=\alpha^{e+1}\mathrm{eq}(\xi_{\ge 6},0)`$ and $\mathsf{Y}(s)=\langle W,\Omega^{C(s)}\rangle$. Each round replaces one secret coordinate of the selector by a public challenge. For $j=0,\ldots,\ell-1$, the prover computes the slope of $\mathsf{Y}$ in coordinate $j$,

```math
\mathsf{d}_j=\mathsf{Y}(\gamma_{<j},0,\mathsf{s}_{>j})+\mathsf{Y}(\gamma_{<j},1,\mathsf{s}_{>j}),
```

and sends $`\mathsf{m}_j=\mathsf{d}_j/\kappa+\mathsf{p}_j`$. The challenge is $\gamma_j$. After the last round, both parties go on to step 5 with the claim $\langle\mathsf{M},\bar{z}\rangle=\Gamma^{\star}$, where

```math
\Gamma^{\star}=\theta+\kappa\sum_j\gamma_j\mathsf{m}_j+\langle G,\Xi\rangle+\langle W,\Omega^{\mathrm{pub}}+\Omega^{C(\gamma)}\rangle+\kappa\Big(\mathsf{u}+\sum_j(\gamma_j\mathsf{p}_j+\mathsf{m}_j\mathsf{s}_j)\Big).
```

The circuit here is the public mixture $C(\gamma)$, and the last term is a linear form in $W$ whose weights the verifier knows. Good challenges must now also have $\kappa\ne 0$. Each round of step 4b is one hash call of the transcript, with its own tweak.

No constraint checks the value of $\mathsf{u}$. None is needed, because $\mathsf{u}$ is committed before $\alpha$, and $\kappa$ gives it a power of $\alpha$ that no equation of step 4 uses. The other factor of $\kappa$ lets Section F treat the new weights as ordinary matrix entries.

The next lemma follows the error in the claim from round to round, whether or not the prover is honest. Completeness and soundness both come from it.

**Lemma 2 (step identity).** Fix any $(W,G)$, messages and challenges. Put $\Sigma=\langle\mathsf{M},\bar{z}\rangle+\theta+\langle G,\Xi\rangle+\langle W,\Omega^{\mathrm{pub}}\rangle$, and for $0\le j\le\ell$ define the error after $j$ rounds as

```math
E_j=\Sigma+\mathsf{Y}(\gamma_{<j},\mathsf{s}_{\ge j})+\kappa\Big(\sum_{i<j}(\gamma_i\mathsf{m}_i+\gamma_i\mathsf{p}_i+\mathsf{m}_i\mathsf{s}_i)+\mathsf{u}+\sum_{i\ge j}\mathsf{s}_i\mathsf{p}_i\Big).
```

It starts at $E_0=\mathcal{E}+\kappa\delta$, where $\mathcal{E}$ is the error of the linear claim for $C(\mathsf{s}(W))$ and $`\delta=\mathsf{u}+\sum_i\mathsf{s}_i\mathsf{p}_i`$ is the error in the sum. It ends at $`E_{\ell}=\langle\mathsf{M},\bar{z}\rangle+\Gamma^{\star}`$. In between,

```math
E_{j+1}=E_j+(\gamma_j+\mathsf{s}_j)\big(\mathsf{d}_j+\kappa(\mathsf{m}_j+\mathsf{p}_j)\big).
```

*Proof.* The two ends are read off from the definitions. By Observation 0, $\mathsf{Y}(s)=\sum_c\mathrm{eq}(s,c)\langle W,\Omega^{C_c}\rangle$ is affine in each coordinate, and its slope in coordinate $j$ at $`(\gamma_{<j},\cdot,\mathsf{s}_{>j})`$ is $`\mathsf{d}_j`$. So the $\mathsf{Y}$ terms of $E_j$ and $`E_{j+1}`$ differ by $`(\gamma_j+\mathsf{s}_j)\mathsf{d}_j`$. Their brackets differ by $`\gamma_j\mathsf{m}_j+\gamma_j\mathsf{p}_j+\mathsf{m}_j\mathsf{s}_j+\mathsf{s}_j\mathsf{p}_j=(\gamma_j+\mathsf{s}_j)(\mathsf{m}_j+\mathsf{p}_j)`$. $\square$

**Lemma 3 (completeness).** Let $W$ be family-valid. For all of the prover's randomness and all challenges with $\kappa\ne 0$, the claims after step 4b and after step 8 hold, and so do the claim $\langle f_1,\Omega_1\rangle=\Gamma$ after step 9 and the verifier's last equation in step 11. For uniform challenges, $m_0\le 17$ and $k_0\le 6$, an attempt aborts with probability below $2^{-184}$.

*Proof.* By Lemma 1, the table is still valid for $C_c$ once $\mathsf{p}$ and $\mathsf{u}$ are written into it. So $\mathcal{E}=0$ by completeness of the base protocol, and $\delta=0$, which gives $E_0=0$. The honest $`\mathsf{m}_j`$ makes the last factor in Lemma 2 zero, so $`E_{\ell}=0`$. Steps 5 to 11 preserve a true claim whatever $\theta,\Xi,\Omega$ are, since with true messages every error polynomial in the proof of Fact 2 is zero.

The proof of the base protocol's Lemma 6 bounds its probability of aborting by $204/q$. The new event $\kappa=0$ needs $\alpha=0$, or $\xi_i=1$ for one of $\nu+2\le 17$ indices. That adds $18/q$, and $`222<2^8`$. $\square$

[Our prover](../../code/shared/blake3-proof/prover/src/prove.rs) implements the selector for $\ell\le 3$. [Its tests](../../code/zero-knowledge/hidden-selector-child-proof/selector/tests/family.rs) include the two members for 5 and 6 above, whose mixture proves 9 when the constraint of (D1) is deleted.

## D. Knowledge soundness

The base protocol's analysis is for a circuit that is fixed in advance, and here the prover chooses the circuit. But the choice is part of the commitment. Each candidate names its own circuit before any challenge is drawn, and the analysis treats candidates one at a time, so it does not matter that they name different ones.

**Theorem 1 (knowledge soundness).** For the relation of family-validity, the protocol has the round errors of the base protocol, except that $\alpha$ has $(e+1)L_0/q$ in place of $eL_0/q$, and each $\gamma_j$ has $L_0/q$. If $e+3\le 2^{31}$, then the largest error $\varepsilon$ is that of the base protocol at the same shape, $L_0/q\le 2^{-31}\varepsilon$, and the bounds of Fact 3 hold in the knowledge game, provided that no listed member or circuit makes a call on the oracle's tweaks.

*Proof.* A candidate fixes $\mathsf{s}(W)\in K^{\ell}$ before $\varrho$, and with it the circuit $C^W=C(\mathsf{s}(W))$. By Observation 0, the verifier's values through step 3, and $\theta,\Xi,\Omega^{\mathrm{pub}}$ in step 4, are those that it would compute for any circuit. So we can apply Fact 1 to each candidate with its own $C^W$, and before $\varrho$, live means family-valid. Call a challenge bad if it makes some non-live candidate live. There are at most $L_0$ times as many of these as for one candidate. Fact 1 counts them through $\lambda_1$, and we continue as follows.

- *After $\alpha$,* live means $E_0=0$. We have $`E_0=\mathcal{E}+\alpha^{e+1}\mathrm{eq}(\xi_{\ge 6},0)\delta`$, which as a polynomial in $\alpha$ has the coefficients of $\mathcal{E}$ up to degree $e$. For a non-live candidate $\mathcal{E}$ is a nonzero polynomial. So $E_0$ is too, whatever $\delta$ and $\xi$ are, and it has at most $e+1$ roots.
- *After $\gamma_j$,* live means $`E_{j+1}=0`$. The values $`E_j,\mathsf{s}_j,\mathsf{d}_j,\mathsf{p}_j,\kappa`$ and $`\mathsf{m}_j`$ are all fixed before $\gamma_j$. By Lemma 2, $`E_{j+1}`$ has degree at most 1 in $\gamma_j$, and at $`\gamma_j=\mathsf{s}_j`$ it equals $E_j$, which is nonzero for a non-live candidate. So it has at most one root, even if $\kappa=0$.

The claim $\Gamma^{\star}$ is of the kind that Fact 2 asks for. So on an accepted transcript without bad challenges, the extractor returns a candidate with $`E_{\ell}=0`$. That candidate is live after $`\gamma_{\ell-1}`$, and hence was live before $\varrho$. It is family-valid, and Lemma 1 names its member.

Both changed errors are at most $2^{31}L_0/q$, which is already a round error of the base protocol, so $\varepsilon$ is unchanged. By (D3) the key and the shape determine the interactive protocol, and the new hash calls extend the transcript's chain with new tweaks. So Fact 3 applies. $\square$

**Beside honest proofs.** In the knowledge game the attacker sees no honest proofs. The base protocol's Theorem 5 lets a classical attacker see the records of $N$ attempts made with true randomness, and bounds the failure of extraction from the new triples. Under the conditions of Theorem 1 it holds for families with the same bounds, with or without the gate of Section G. Its proof takes the bad challenges from our round errors, and changes in three more places. A triple is new if its family and statement were never requested together, and by (D3) its first transcript call is then no prover's, while the added calls only extend the transcript's chain. A record gains the new messages, and the bound of Section E holds for records, as Theorem C.1 behind Fact 4 does. And the event $\kappa=0$ adds $(\nu+3)/q$ to the $(187+m_0)/q$ that bounds the chance of aborting. The sum is at most $`232/q<2^{-184}`$, since a hiding shape has $\nu\le 19$ and $m_0\le 23$. As there, quantum queries and merged proofs are not covered.

## E. Circuit indistinguishability

The base protocol hides its witness by giving everything that it reveals a mask of its own. The selector adds only the messages $`\mathsf{m}_j`$, and each of them has its pad. The one thing to watch is that these pads are themselves part of $W$, so other messages depend on them. We handle this by fixing the pads first. From then on they are just more words of the witness, and the base protocol's masks hide them with the rest.

**Theorem 2 (circuit indistinguishability).** Let the prover use true randomness, for the selector pads too, and take any hash functions that Fact 4 allows. Then the advantage in the circuit-indistinguishability game is at most $\sqrt{2Nn_02^{256-64n_s}}$.

*Proof.* We apply Fact 4 to the relation of family-validity. By Lemma 1, we may take a witness to be $W$ off the zone, without the words of $\mathsf{p}$ and $\mathsf{u}$. By (D3), all members have the same key and tweaks, and one prover serves them all, so they share the functions and the aborts that Fact 4 allows. When $\kappa=0$ the attempt aborts, and we put $`\mathsf{m}_j=\mathsf{p}_j`$ only so that the protocol is defined.

For (U), recall that $\chi_0=1$. So $u_0[x]$ is the uniform vector $`((W[\eta,0])_{\eta},G[0])`$ plus terms in the witness and the rest of the randomness.

For (PWI), fix good challenges. We cut the prover's randomness, and a list of outputs, into numbered blocks. Output $i$ will depend only on the randomness up to block $i$, and will be uniform however the earlier blocks are fixed. By induction on $i$, the outputs are then jointly uniform.

First look at the verifier's claim. The weights $\Xi$ depend only on the challenges, and are supported on $I_p$. The weights $\Omega$ and $\Omega'$ depend only on the challenges and $\mathsf{m}$, and the constant $\theta$ only on $\mathsf{x}$, the challenges and the values sent. Step 4b changes no weight on the zone. So $\Omega$ still vanishes on $I_q\cup I_p$ and keeps its entry at $`p^{*}`$, which gives $`\Omega'[p^{*}]=v_1\lambda_2\,\mathrm{eq}(r'',\eta^{*})\ne 0`$.

Block 0 is the new one, with randomness $\mathsf{p}$ and output $\mathsf{m}$. By (D2) and Observation 0, the slope $`\mathsf{d}_j`$ reads neither $\mathsf{p}$, nor $\mathsf{u}$, nor the zone. So it is a constant, and $\mathsf{m}$ is uniform on $F^{\ell}$. Fixing $\mathsf{p}$ then fixes $\mathsf{m}$, $\Omega$, $\Omega'$ and all of $W$ off the zone. Blocks 1 to 7 are those of Theorem F.2 of [the page on unlinkable re-proofs](unlinkable-reproofs.md).

| Block | Randomness | Output | Why it is uniform |
| --- | --- | --- | --- |
| 1 | $W$ on $I_m$ | $S'$ | Entry $i$ reads bit $i$ of these words, with weights $\lambda_2\varpi$ that span $F$ over $`\mathbb{F}_2`$. |
| 2 | $`W[\cdot,p^{*}]`$ | $\phi=\langle f_W,\Omega'\rangle$ | It is $`\Omega'[p^{*}]f_W[p^{*}]`$ plus earlier terms, and the $\mathrm{eq}(r'',\eta)$ span $F$ over $K$. |
| 3 | $`\dot{a}_l,\dot{b}_l`$ | $a_l^{+},b_l^{+}$ | $\lambda_1\ne 0$. |
| 4 | The rest of $G$ on $I_p$ | All padded values | Each has its own pad. The value under it reads only earlier blocks, as $\Omega$ vanishes on $I_q\cup I_p$. |
| 5 | $W$ on $I_p$ | $f_1$ on $I_p$ | The $\mathrm{eq}(r'',\eta)$ span $F$ over $K$. |
| 6 | $W$ on $I_q$ | The first $n_r$ entries of each opened symbol | The $\chi_p$ with $`p<64`$ interpolate any values at $t_0\le 64$ distinct points. |
| 7 | $G$ off $I_p$ | $f_1$ off $I_p$ | $\lambda_3\ne 0$. |

Everything else in the view follows from these outputs, $\mathsf{x}$ and the challenges. In step 9 we have $e_2=(\langle f_1,\Omega'\rangle+\phi)/\lambda_3$, and by Lemma 3, $e_0=\langle f_1,\Omega_1\rangle+\lambda_3\theta+\lambda_3^2e_2$. The last entry of an opened symbol is $`(\mathrm{Enc}(f_1)[x]+\sum_{\eta}\mathrm{eq}(r'',\eta)u_0[x]_{\eta})/\lambda_3`$. So the view is a function of a uniform tuple, and the function is the same for every member and witness. $\square$

The theorem gives a simulator, and it extends to a prover that expands its randomness from a seed. A seed may be used again, even by a different program, so we must say what a program is. A *build* is a deterministic map from randomness and input to an attempt's result, which meets the conditions of Fact 4. It fixes how the randomness is divided among the masks, $T$ and the salts, and it takes the least nonce wherever the base protocol asks for a proof of work. We assume that distinct builds have distinct *build digests*.

**Corollary 3 (simulation and seeded randomness).**

(a) Suppose that a map $`\mathsf{x}\mapsto W^{*}(\mathsf{x})`$ gives a family-valid table for every statement, as one member's trapdoor branch does, given a preimage. Then proving with $`W^{*}(\mathsf{x})`$ simulates the proofs of all members, within the bound of Theorem 2.

(b) Let all of the prover's randomness be

```math
\mathrm{PRF}(\mathrm{seed};\ \text{build digest},\ \text{family key},\ \mathsf{x},\ W\text{ off the zone with }\mathsf{p}=\mathsf{u}=0,\ \text{attempt number},\ \text{fresh bytes if any}).
```

Let $\mathrm{Adv}$ bound the advantage of a distinguisher that runs the attacker and the provers in telling this function, under the distinct seeds in use, which are independent, uniform and secret, from independent random functions. Seeds may repeat, provided that the same pairs of attempts have equal seed and input for both values of $b$. Then the advantage in the game is at most $`2\,\mathrm{Adv}`$ plus the bound of Theorem 2, summed over builds and families.

*Proof.* Part (a) is the game with $`W^1=W^{*}(\mathsf{x})`$. For (b), replace the PRF by random functions, once for each $b$, with a reduction that runs the prover. Distinct pairs of seed and input now get independent true randomness. Equal pairs have the same build and the same randomness, so they repeat an earlier result, which a reduction to Theorem 2 can copy. A hybrid over builds and families sums the bounds. $\square$

So a replayed secret seed shows only which inputs were repeated. This needs the build digest. Without it, two builds of our prover can draw the same pads from one seed and input, and then meet different challenges, say $\alpha$ and $`\alpha^{*}`$. Adding their messages cancels the pads. At the gate of Section G, the first messages sum to $`\mathsf{d}'_0(1/\alpha+1/\alpha^{*})`$, which exposes the slope $`\mathsf{d}'_0`$. For the member without a child in Section I, that slope is a public constant, so an observer can tell which member ran. [A test](../../code/zero-knowledge/hidden-selector-child-proof/prototype/tests/attacks.rs) does this on full-size cells.

Our prover's function for (b) is a chain of hash calls that starts from the seed as its key. It absorbs fresh system randomness, a digest of the running program, the family key, $\mathsf{x}$ and $W$ off the zone, before the pads are written into it. Its output has 256 bits, and is expanded into the masks, $T$, the salts and the pads. With this function taken as a random oracle on $N=2^{40}$ fresh seeds of that size, Section G of [the base protocol's page](../short-proofs/blake3-leaf-proof.md) puts $`2\,\mathrm{Adv}`$ at $2^{-151}$ for $2^{64}$ classical queries, and at $2^{-42}$ for as many quantum ones. So against that many quantum queries the seed, and not the $2^{-98.7}$ of Theorem 2, sets the bound for the proofs of Section J.

## F. Pieces and deferred claims

A verifier should not pay $2^{\ell}$ times for what the members share, and a merge proof should be able to take a family's proof as its child. Linearity gives us both.

**Pieces.** The four members of Section H agree on everything but two signature checks, each of which comes in two kinds. So five *pieces* describe them all: the common rules, and each kind of check at each action. In general, write $`C_c=\sum_{i:c\in I_i}P_i`$. Here the pieces $P_i$ are circuits, $`I_i\subseteq\{0,1\}^{\ell}`$ is the set of members that contain $P_i$, and $I_0$ is the whole cube. Exchanging sums gives

```math
C(s)=\sum_iw_i(s)P_i,\qquad w_i(s)=\sum_{c\in I_i}\mathrm{eq}(s,c).
```

The common piece has $w_0=1$, and in the example the two pieces of action $j$ have the weights $1+s_j$ and $s_j$. The verifier reads each piece once, however many members contain it.

**How the base protocol merges.** The matrices of all circuits form one public table, the *registry* $\mathsf{R}[\xi',\mathrm{slot},\mathrm{index},\mathrm{word}]$, padded with zeros. An entry is the weight that one linear form gives to one word of $W$. The index says which circuit, the slot says which of its tables (and in a dot lane, which $i$), and $\xi'$ says which entry of that table. Index 0 holds the block matrices.

The verifier needs the registry for only two values: $v_1$ in step 5, and the extension $v_2$ of $\Omega^C$ at $(r'',\rho)$. So it splits in two. A succinct verifier $V'$ takes these values on trust, as *hints*, and leaves two *deferred claims* that the hints are right. Each claim reads $\langle\mathsf{R},\upsilon\rangle=v$, where the weights $\upsilon$ are a tensor product, so that their extension is cheap to evaluate. A merge proof runs $V'$ on each of its children, whose circuits it names by numbers called *ids*. It then *accumulates* their claims: one sumcheck reduces them all to a single claim about $\tilde{\mathsf{R}}$ at a random point, which is the accumulator.

We use two results on merging from [the base protocol's page](../short-proofs/blake3-leaf-proof.md). Its Lemma 9 bounds the probability that an accumulation turns a false claim into a true one, (a) with random challenges and (b) with challenges from a random oracle. Its Proposition 3 follows an accepted merge proof down its tree. Given correct merge circuits, it finds a valid witness for every wallet proof, unless an extraction fails, an accumulation makes that error or a hash collides.

**A family in the registry.** Store each piece $P_i$ at an index $`\mathrm{id}_i`$ of its own. Where a single circuit's claim picks out one index, a family's claim will spread over its pieces, with the weights $w_i(\gamma)$. Store the linear forms $`\mathsf{p}_j,\mathsf{s}_j,\mathsf{u}`$ with the common piece, at $\xi'=0$ of $2\ell+1$ further slots of $`\mathrm{id}_0`$. These slots name no table, and are otherwise zero at every $`\mathrm{id}_i`$. Not every index holds a whole circuit, so the ids need a condition.

- (D4) The ids that a merge proof allows for its children, or a validator for unmerged proofs, are constants. An id names either a listed circuit, and is then the index that holds its matrices, or a listed family, and is then a number that is never read as an index. It fixes the key and, for a family, $\ell$, the indices of the pieces and the $w_i$. Distinct ids of wallet circuits and families have distinct keys, while the merge circuits of one registry share its key and carry their id among the public words. Index 0, unused indices and the indices of pieces name no circuit. Setup tests that the pieces stored in $\mathsf{R}$ sum, on the slots that name tables, to the members that the family key digests, and that the further slots are filled as above.

Without it, a prover could name an unused index for the pieces that check signatures, and prove against the zero matrices there. All its claims are then true. In [our tests](../../code/zero-knowledge/hidden-selector-child-proof/prototype/tests/attacks.rs), a merge accepts such an unsigned spend exactly when the indices are left to the prover.

**Proposition 4 (families can be merged).** Add the weights of the last term of $\Gamma^{\star}$ to $\Omega^{C(\gamma)}$, and let $v_2$ be the extension of the sum at $(r'',\rho)$. Then $v_2=\langle\mathsf{R},\upsilon\rangle$ for

```math
\upsilon=\mathrm{eq}(\xi_{\ge 6},\cdot)\otimes\mathrm{coef}\otimes\mathrm{wid}\otimes\mathrm{eq}((r'',\rho),\cdot),
```

where $\mathrm{wid}$ is $w_i(\gamma)$ at $`\mathrm{id}_i`$ and 0 elsewhere, and $\mathrm{coef}$ is a function of the challenges and $\mathsf{m}$. Under (D4), the base protocol's Lemma 9 and Proposition 3 hold with families for the wallet proofs, and with "family-valid" for "valid".

*Proof.* By step 4, each piece $P$ has $`\Omega^P=\sum_{\xi',\mathrm{slot}}\mathrm{eq}(\xi_{\ge 6},\xi')\,\mathrm{coef}[\mathrm{slot}]\,P[\xi',\mathrm{slot},\cdot]`$. Here $\mathrm{coef}[\mathrm{slot}]$ is a power of $\alpha$ or $\mu$, times $`\mathrm{eq}(\xi_{3..5},i)`$ in a dot lane. Summing with the weights $w_i(\gamma)$ gives $\Omega^{C(\gamma)}$. Give the slots of $`\mathsf{p}_j`$, $`\mathsf{s}_j`$ and $\mathsf{u}$ the coefficients $\alpha^{e+1}\gamma_j$, $`\alpha^{e+1}\mathsf{m}_j`$ and $\alpha^{e+1}$. Since $w_0=1$, and $\xi'=0$ supplies the other factor of $\kappa$, these slots contribute the last term of $\Gamma^{\star}$.

Lemma 9(a) holds for any claims. Lemma 9(b) needs a complete reading of an accumulation call to fix all the input claims. That reading contains each child's chain of transcript calls, and so its key, $\mathsf{m}$ and all its challenges. By (D4) the key of a family fixes its id, and with it the indices and the $w_i$, so these fix $\upsilon$. Proposition 3 uses only that $V'$ with true hints is the verifier for the named id. The formula for $v_2$ says so, given that $\mathsf{R}$ holds what (D4) tests. $\square$

A merge proof computes the very hash that Fact 3 models as a random oracle. So, as for single circuits, only [the random-oracle heuristic](../../07-recursion.md) rules out a failed extraction or accumulation.

## G. The gate

The gate checks that $\mathsf{y}=\mathcal{P}(\mathsf{r})$ for a committed point $\mathsf{r}$ and a committed value $\mathsf{y}$. We add this equation to the linear claim, under a fresh power of $\alpha$. It is not linear in $\mathsf{r}$, but neither was $\mathsf{Y}(\mathsf{s})$ in $\mathsf{s}$. So we run the rounds of step 4b again, and they trade $\mathcal{P}(\mathsf{r})$ for the value of $\mathcal{P}$ at a public point, plus a linear correction.

A family *with a gate* also fixes a public polynomial $\mathcal{P}:F^k\to F$ that is affine in each coordinate. It reserves further distinct words off the zone, the same in all members. These hold the coordinates $`\mathsf{r}_j`$ and pads $`\mathsf{p}'_j`$ for $`j<k`$, the value $\mathsf{y}$ and a sum $\mathsf{u}'$. Each is an element of $F$, stored in three words like a selector pad. Condition (D2) extends to $\mathsf{p}'$ and $\mathsf{u}'$, and (D3) to $\mathcal{P}$ and $k$: the family key covers both, with the positions of the new words, and the shape field fixes $k$. Members may read $\mathsf{r}$ and $\mathsf{y}$. A table $W$ is *gate-valid* if it is family-valid and $\mathsf{y}=\mathcal{P}(\mathsf{r})$.

**Step 0.** The prover also draws $\mathsf{p}'$ uniformly, and sets $`\mathsf{u}'=\sum_j\mathsf{r}_j\mathsf{p}'_j`$.

**Step 4c.** This step follows step 4b. Put $\kappa_1=\alpha^{e+2}$ and $\kappa_2=\alpha^{e+3}$. For $j=0,\ldots,k-1$, the prover computes the slope

```math
\mathsf{d}'_j=\mathcal{P}(\gamma'_{<j},0,\mathsf{r}_{>j})+\mathcal{P}(\gamma'_{<j},1,\mathsf{r}_{>j}),
```

and sends $`\mathsf{m}'_j=\kappa_1\mathsf{d}'_j/\kappa_2+\mathsf{p}'_j`$. The challenge is $`\gamma'_j`$. As in step 4b, each round is one hash call of the transcript, with its own tweak. With $v_3=\mathcal{P}(\gamma')$, step 5 then starts from

```math
\Gamma^{\star\star}=\Gamma^{\star}+\kappa_1(v_3+\mathsf{y})+\kappa_2\Big(\mathsf{u}'+\sum_j(\gamma'_j\mathsf{m}'_j+\gamma'_j\mathsf{p}'_j+\mathsf{m}'_j\mathsf{r}_j)\Big).
```

The new weights touch only the gate's $6k+6$ words, and $V'$ evaluates their extension itself. But $\mathcal{P}$ encodes whole circuits, so $V'$ takes $v_3$ as a third hint. That leaves a third deferred claim.

- (D5) The polynomial $\mathcal{P}$ is $\tilde{\mathsf{R}}$ with some coordinates set to zero, and setup tests this. The family's id fixes $k$ and those coordinates. Every verifier, whether outside a circuit or in a merge proof of any level or arity, either decides the claim $v_3=\mathcal{P}(\gamma')$, or absorbs $v_3$ into its transcript after the child's last state, $v_1$ and $v_2$, and accumulates the claim. The shape fixes the number of claims.

Every user depends on (D5), including those who never use a child. The verifier's last equation is affine in $v_3$. Wherever the third claim is dropped, a prover with an invalid witness can simply solve for the $v_3$ that makes the equation hold. In [our tests](../../code/zero-knowledge/hidden-selector-child-proof/prototype/tests/attacks.rs), a cell that creates value passes a merge in this way when the merge drops the claim, and fails otherwise.

**Theorem 5 (the gate).** Lemma 3, Theorems 1 and 2 and Corollary 3 hold with gate-validity for family-validity, for the verifier that computes $v_3$ itself. Under (D5) so does Proposition 4, with three deferred claims for each proof of the family. The round error is now $(e+3)L_0/q$ for $\alpha$, and $L_0/q$ for each $`\gamma'_j`$. In Corollary 3(b), the PRF's input also has $\mathsf{p}'=\mathsf{u}'=0$.

*Proof.* A candidate fixes the gate's error $g=\mathsf{y}+\mathcal{P}(\mathsf{r})$ and the error $`\delta'=\mathsf{u}'+\sum_j\mathsf{r}_j\mathsf{p}'_j`$ in the sum. Define the error after $j$ rounds of step 4c as

```math
E'_j=E_{\ell}+\kappa_1\big(\mathsf{y}+\mathcal{P}(\gamma'_{<j},\mathsf{r}_{\ge j})\big)+\kappa_2\Big(\sum_{i<j}(\gamma'_i\mathsf{m}'_i+\gamma'_i\mathsf{p}'_i+\mathsf{m}'_i\mathsf{r}_i)+\mathsf{u}'+\sum_{i\ge j}\mathsf{r}_i\mathsf{p}'_i\Big).
```

It starts at $`E'_0=E_{\ell}+\kappa_1g+\kappa_2\delta'`$ and ends at $`E'_k=\langle\mathsf{M},\bar{z}\rangle+\Gamma^{\star\star}`$. The proof of Lemma 2 used only that $\mathsf{Y}$ is affine in each coordinate, so

```math
E'_{j+1}=E'_j+(\gamma'_j+\mathsf{r}_j)\big(\kappa_1\mathsf{d}'_j+\kappa_2(\mathsf{m}'_j+\mathsf{p}'_j)\big).
```

For completeness, honest values give $`E'_k=0`$. No new abort is needed, since $\kappa\ne 0$ implies $\kappa_2\ne 0$.

For soundness, before $\alpha$ we add $g=0$ to the meaning of live. As $g$ reads no challenge, no count of bad challenges grows. After $\alpha$ and $j$ rounds of step 4b, live means $E_j+\kappa_1g+\kappa_2\delta'=0$. At $j=0$ the left side is a polynomial in $\alpha$ of degree at most $e+3$. It has the coefficients of $\mathcal{E}$ up to degree $e$, and $g$ at degree $e+2$, so it is nonzero for a non-live candidate. Through step 4b the added terms are constant, and the argument of Theorem 1 stands. After $`\gamma'_j`$, live means $`E'_{j+1}=0`$, and the same argument gives at most one root in each round. Facts 2 and 3 finish as before, since the key and the shape fix $\mathcal{P}$, $k$ and the new calls.

For privacy, let block 0 have the randomness $(\mathsf{p},\mathsf{p}')$ and the output $(\mathsf{m},\mathsf{m}')$. No slope reads a pad or a sum, $v_3$ is a function of the challenges, and the new weights miss the zone. So the rest of Section E is unchanged.

For merging, the third claim has the weights $\mathrm{eq}((\gamma',0),\cdot)$, which the child's id and transcript fix, and by (D5) the reading contains $v_3$. The accumulation now absorbs thirteen words per child in place of ten, so at most one child's state still ends in the eight words of a call, which is what the reading rule of Lemma 9(b) uses. The number of claims in the errors of Lemma 9 counts the third ones. Finally, $V'$ with three true hints is the verifier that computes them. $\square$

## H. Two signature verifiers

To accept two signature schemes, we give each of a cell's two actions one selector bit, which says which verifier runs there. The prover sets that bit, so the circuit must tie it to the scheme that the account's policy names.

A policy names its scheme by a word. A public table $\mathrm{tab}$ maps each listed word to one of two verifiers, $`\mathrm{Vf}_0`$ and $`\mathrm{Vf}_1`$. The table consists of constants in the members, so the family key covers it. Each verifier comes with a public *filler*, a key, message and signature that it accepts, for actions with no signature to check.

In the relation that we want, the *target relation*, some common rules give each action $`j\in\{0,1\}`$ a listed word $`\mathrm{alg}_j`$, a key, a message and a bit that says whether it is *active*. An active action holds a signature that the verifier $`\mathrm{tab}(\mathrm{alg}_j)`$ accepts for that key and message. Member $`c\in\{0,1\}^2`$ checks the common rules, and two more things for each action $j$:

- the *tie*, that $\mathrm{tab}$ maps $`\mathrm{alg}_j`$ to verifier number $c_j$;
- that $`\mathrm{Vf}_{c_j}`$ accepts a triple in the witness, which has the action's key and message if the action is active.

**Proposition 6 (the family proves the target relation).** For any two verifiers, target witnesses and members' witnesses map to each other, keeping the common part and the active signatures.

*Proof.* Given a target witness, let $c_j$ be the number of the verifier $`\mathrm{tab}(\mathrm{alg}_j)`$, and use fillers at inactive actions. Conversely, the tie ensures that a member ran that very verifier. $\square$

Without the tie, a flaw in either verifier would expose the accounts of both. [Our tests](../../code/zero-knowledge/hidden-selector-child-proof/prototype/tests/attacks.rs) replace $`\mathrm{Vf}_1`$ by a verifier that accepts everything. An unauthorized spend from an account under $`\mathrm{Vf}_0`$ then passes exactly when the tie is deleted. The prototype lists the two words $1$ and $X$, and each piece that holds a verifier equates $`\mathrm{alg}_j`$ with that verifier's word. The trapdoor branch is among the common rules, so every member has it.

The proposition is about relations. It passes to tables if the circuits are *correct*, meaning that their valid tables decode to witnesses of their stated relations, and that every such witness has a valid table. For our circuits this is an assumption, which we test. The common rules transcribe those of [the cell prototype](../../code/shared/cell-prototype/), and the tests above attack them and the rules that count approvals. Each attack violates a named group of constraints, and succeeds once that group is deleted. An account's spend authority, also over its transparent inputs, then rests on its own verifier and scheme. Two more rules lie outside our proofs. The table is fixed for each *consensus branch*, the period between two network upgrades (Appendix A.3 of [the cell design](../systems/cell-design.md)). And a signing device signs for the verifier that the table of its branch names.

## I. A threshold by a hidden child

Inline, each further signature makes every cell larger. But a cell can verify a proof of sixteen signatures in about as many hash calls as it takes to verify four directly, so we move them into a child. We also give the child as little power as we can. It vouches only for the approvals of accounts that have opted in, so even a forged child cannot create value or replace anyone else's signatures.

**The cell.** We start from the cell relation of [our page on joint payments](../wallets/session-memory-joint-payments.md). Let $H$ and $H'$ be hashes in distinct domains, on fixed injective encodings. Action $a$ has a message $`\mathrm{msg}_a`$, and opens a policy $`\mathrm{pol}_a=H(\mathrm{alg},\mathsf{o}_a,t_a,\mathrm{kr}_a)`$. Here $1\le t_a\le 15$ is the threshold, $`\mathrm{kr}_a`$ is the root of a key tree with 16 leaves, and $`\mathsf{o}_a`$ is the opt-in bit that we add. An approval is a leaf index below 16, a path from that leaf to the root, and a signature on the message that is valid under the leaf's key and the policy's scheme. Every listed scheme has an inline check.

Write $\mathrm{Com}$ for the relation's rules other than the signature check. They cover notes, balance, the range of actions that a signature authorizes, and the *links*, which are commitments that carry state from one cell to the next. They also split a transaction's actions into *runs*, each with one policy and one message. A run keeps two counters: $\mathrm{need}$, the number of approvals still missing, and $\mathrm{last}$, the least leaf index still allowed. The rules start a run at $(\mathrm{need},\mathrm{last})=(t,0)$, carry the pair unchanged between actions, and require $\mathrm{need}=0$ at the end.

**The child.** The *approval circuit* serves both actions of a cell, which it calls *sides* 0 and 1. A bit $`\mathsf{e}_j`$ says whether side $j$ uses it, and its statement is

```math
\mathsf{a}=H'(\mathrm{msg}_0,\mathrm{pol}_0,\mathrm{msg}_1,\mathrm{pol}_1,\mathsf{e}_0+2\mathsf{e}_1).
```

It opens $`\mathrm{pol}_j`$ if $`\mathsf{e}_j=1`$. It has 16 signature checks, each with one bit for whether it is active and one for its side. An active check holds an approval for its side, and side $j$ has $`\mathsf{e}_jt_j`$ of them. The number $16\cdot\mathrm{side}+\mathrm{index}$ rises strictly over the active checks, so no side counts a leaf twice.

A proof of this circuit is then *wrapped*, in a merge proof with one child. The wrap and its accumulator form the certificate $(\pi,\mathrm{acc})$. The block matrices, the approval circuit and the wrap's circuit fill a subcube of $\mathsf{R}$, a small registry $`\mathsf{R}_H`$ of its own with a key $`\mathrm{key}_H`$. Its extension is the gate's $\mathcal{P}$, with $k=43$. The wrap is a merge circuit of $`\mathsf{R}_H`$ that allows only the approval circuit's id. The ids of these two circuits are allowed nowhere else under (D4), and their shapes differ from that of cell proofs, so their tweaks do too.

- (D6) The weights of the claims $v_1$, $v_2$ and $\mathrm{acc}$ vanish off the subcube, for index 0 and the ids of the approval circuit and the wrap. The key $`\mathrm{key}_H`$ differs from all other keys. The cell's accumulation starts from it, and its calls have their own id in the tweak. Neither the approval circuit nor the wrap has a trapdoor branch.

**The members.** The family has $\ell=1$ and a gate. Both members check $\mathrm{Com}$, and both have the trapdoor branch.

- *Member 0* is the ordinary cell. Each action may check one approval inline, if $\mathrm{need}>0$ and the index is at least $\mathrm{last}$. It then sets $\mathrm{last}$ to the index plus 1, and lowers $\mathrm{need}$ by 1. The pair $(\mathsf{r},\mathsf{y})$ is unconstrained, and an honest prover takes $(0,\mathcal{P}(0))$.
- *Member 1* has no inline check, and never changes $\mathrm{last}$. Action $j$ has a bit $`\mathsf{e}_j`$ which, when set, requires $\mathsf{o}=1$ and puts $\mathrm{need}$ to 0 at once. The member computes $\mathsf{a}$ from its own $`\mathsf{e}_j\mathrm{msg}_j`$, $`\mathsf{e}_j\mathrm{pol}_j`$ and $`\mathsf{e}_j`$, and from $\mathsf{a}$ the wrap's statement, the hash chain $\mathrm{stmt}(\mathsf{a})$. It runs a merge proof's checks on the certificate: $V'$ on $\pi$, with hints $v_1$ and $v_2$, and the accumulation of $v_1$, $v_2$ and $\mathrm{acc}$. The wrap's id, its height 1 in the tree of proofs, the length of $\mathrm{acc}$ and the key $`\mathrm{key}_H`$ are constants. Finally it sets $(\mathsf{r},\mathsf{y})$ to the accumulator that these checks output.

**Proposition 7 (thresholds).** Under (D4) to (D6), let all circuits be correct. Take a transaction and the statements that a validator computes for its cells, by rules V1 and V3 of [the page on joint payments](../wallets/session-memory-joint-payments.md), so that both ends of a link read the same value. For parts (a) and (b), take for every cell a gate-valid table for its statement that uses no trapdoor branch. (A table that uses one decodes, by correctness, to a witness that contains a preimage of zero under the reserved call. This is the first exception in part 3 of the theorem.)

(a) Unless a hash collides, each cell meets $\mathrm{Com}$, and every run whose policy has an opening with $\mathsf{o}=0$ has $t$ approvals at distinct leaves, in inline checks of member 0. This depends on no certificate.

(b) Fix any map $\mathrm{Ext}$ from proofs to tables. Every run has $t$ approvals at distinct leaves, inline or in $\mathrm{Ext}$ of a proof of the approval circuit, with three exceptions: $\mathrm{Ext}$ gives an invalid table for an accepted wrap or proof of the approval circuit; an accumulation in a cell, or in a wrap under $`\mathrm{key}_H`$, turns a false input claim into a true output; or a hash collides.

(c) Conversely, take a cell whose two actions meet $\mathrm{Com}$ as one run with $\mathsf{o}=1$, and $t\le 15$ approvals for it at distinct leaves. Unless one of the two provers of the certificate aborts, member 1 has a gate-valid table for the cell. If a preimage for the trapdoor exists, the proofs of both members can be simulated within the bound of Theorem 2.

*Proof.* (a) A gate-valid table is valid for the member that it names (Lemma 1), and both members check $\mathrm{Com}$. The public words are a digest of the cell's statement, so without a collision the table meets $\mathrm{Com}$ on the fields that the validator computes. The proof of Lemma 2 of the page on joint payments uses $\mathrm{Com}$ and the shared links to show that the state follows one execution through all the actions. So the actions split into runs. All actions of a run have one message and one value $\mathrm{pol}$, and the run takes $\mathrm{need}$ from $t$ to 0. Unless $H$ collides, every opening of $\mathrm{pol}$ is the same, so each action of a run as in (a) has $`\mathsf{o}_a=0`$. In a cell of member 1, the run's actions then have $`\mathsf{e}_j=0`$, and leave the counters unchanged. So $\mathrm{need}$ falls from $t$ to 0 by $t$ inline checks. Nothing else changes $\mathrm{last}$ within the run, so their indices rise strictly.

(b) A run with no $`\mathsf{e}_j=1`$ is as in (a). Otherwise, take a cell in which it has $`\mathsf{e}_j=1`$, and suppose that no exception occurs. The gate says that this cell's output claim $\mathsf{y}=\mathcal{P}(\mathsf{r})$ is true. By (D6), each of its input claims $v_1$, $v_2$ and $\mathrm{acc}$ is the same claim on $`\mathsf{R}_H`$ as on $\mathsf{R}$. So this is an accumulation as in the base protocol's Lemma 9, with $`\mathsf{R}_H`$ for the registry, and its input claims are true.

With true hints $V'$ is the full verifier. So $\pi$ is accepted under $`\mathrm{key}_H`$, with public words computed from $`(\mathrm{key}_H,\mathrm{stmt}(\mathsf{a}),\mathrm{acc})`$ for a true $\mathrm{acc}$. The constants of member 1 supply the other tests of the base protocol's outer verifier: the id names a merge circuit, $\mathrm{acc}$ has that circuit's length, and the height is 1. Its Proposition 3 holds for any registry with its key, so we may apply it to $\pi$, with $`\mathsf{R}_H`$ and $`\mathrm{key}_H`$. Its three events are among our exceptions. It gives one proof below $\pi$, of the approval circuit, with a valid table for a statement $\mathsf{a}'$ such that $\mathrm{stmt}(\mathsf{a}')=\mathrm{stmt}(\mathsf{a})$. Without a collision $\mathsf{a}'=\mathsf{a}$.

By (D6) this table has no trapdoor to use. It opens $\mathsf{a}$ under $H'$ as the cell does, so its side $j$ is in use, with the run's message and policy, and it opens that policy under $H$ to the run's scheme, threshold and root. Side $j$ then has $t$ active checks, each with an approval. Their numbers $16j+\mathrm{index}$ rise strictly, so the leaves are distinct.

(c) Put $`\mathsf{e}_0=1`$ and $`\mathsf{e}_1=0`$. Sort the approvals by index, give them to $t$ checks on side 0, and give fillers to the inactive checks. This is a witness of the approval circuit for $\mathsf{a}$. By completeness of the base protocol, a proof of it that does not abort is accepted. An honest accumulation of true claims passes its check and outputs a true claim for all challenges, because with true messages each of its rounds keeps the claim true. So the wrap's witness is valid, its proof $\pi$ is accepted, and $\mathrm{acc}$ is true. For the same reasons member 1's checks pass and output a true claim. Action 0 puts $\mathrm{need}$ to 0 and action 1 leaves it there, so the witness meets all the rules of member 1, and its table is gate-valid.

For the simulator, fix any witness of member 0 for some statement. With a preimage and the pair $(0,\mathcal{P}(0))$, it gives a gate-valid table for every statement. Apply Corollary 3(a), in the form of Theorem 5. $\square$

With $t\le 2$, and a range that closes at action 1, the cell of part (c) also has an honest witness for member 0, and Theorem 5 compares the two directly. Otherwise it has none for the same statement: for $t>2$ two inline checks are too few, and in a range that stays open the outgoing link commits to $\mathrm{last}$, which only member 0 changes. The member is then hidden only through the trapdoor.

The second exception in (b) is rare when the hash is ideal. Run member 1's checks on a certificate outside a circuit, with a random oracle. The proof of the base protocol's Lemma 9(b) uses only the check of the child and the accumulation, and it goes through with $`\mathrm{key}_H`$ as the key from which a transcript points to its header. So it bounds an error in the cell's accumulation, with round error $2/q$ for three claims, and the lemma itself does the same for the wrap's checks, with two. Inside the circuits the calls are those of BLAKE3, and the first two exceptions are left to the assumption stated after the main theorem. The gate is what makes the exceptions the only way. In [our tests](../../code/zero-knowledge/hidden-selector-child-proof/prototype/tests/attacks.rs), a certificate made against zero matrices, with no signature behind it, meets every constraint of member 1 and fails at the gate. With the gate's words cut loose from the accumulator it spends from an account that has opted in, and still not from one that has not.

**What fits.** A certificate holds at most 16 approvals for its two sides together. Since member 1 has no inline check, using the child beside an account with $\mathsf{o}=0$ costs a further cell.

**Both schemes and the child.** The two uses combine in a family with $\ell=3$. Its first four members are those of Section H, and the other four selector values name the member with a child. Six pieces describe it: the common rules, each verifier at each action, and the check of the certificate. Each check of the approval circuit holds both verifiers, with a bit that picks one and is tied to the scheme of its side's policy. That takes 7,124 hash calls in place of 4,340. Proposition 7 and its proof hold for this family, with any of the first four members for member 0, because the tie makes each inline check one under the policy's scheme (Proposition 6). Of the indices 1 to 15 in the prototype's registry, the subcube takes 1 to 3 and the pieces 4 to 9, which leaves six for merge circuits.

**Further rules.** The design also needs the following, which our proofs do not cover.

- Enrolling an account binds $\mathsf{o}$ and shows it to the user. It is 1 only for shared accounts with $t\ge 3$, and so never for the account that authorizes transparent inputs, which in the cell design cannot be shared. Wallets enforce the restriction on $\mathsf{o}$, unless it is added to $\mathrm{Com}$.
- The approval circuit follows the table $\mathrm{tab}$ of its consensus branch.
- The seeded randomness of salts and links also hashes the member and the certificate. A replayed seed still shows whether two lists of signatures are equal.
- The certificate is canonical, and is checked outside the circuit first. The computer that proves tests each signature under the key in its own copy of the key tree, drops invalid and repeated ones, and only then takes the $t$ least indices. It also verifies the child proof itself. Without the first of these checks, one signer who sends an invalid signature [stalls the others](../../code/zero-knowledge/hidden-selector-child-proof/prototype/tests/attacks.rs).

**What shows.** Provers, makers of certificates and holders of the policy see $t$ and the member, and whoever makes certificates can link the spends that use them. An outsider can time the prover. Proving takes 166 ms without a child and 175 ms with one, and the certificate adds 1.4 s before that. One fixed delay, the same for all accounts and before every release, hides this only if no honest prover overruns it, since a late proof points to a child. The medians already come to 1.6 s, thirteen times the 123 ms that an ordinary cell takes in a design with no child, and a delay of that length is not enough: about half of the proofs with a child would be late, and the others on time. The slowest of [15 certificates](../../code/zero-knowledge/hidden-selector-child-proof/prototype/bench.out) took a tenth longer than the median, and the delay must also cover the slowest machine in use. No delay helps against someone who watches the load on the computer that proves. Sixteen inline checks need no such delay, since they run one circuit for every account, and take 486 ms, under a third of the 1.6 s.

## J. Parameters and measurements

**The prototype.** [Our prover](../../code/shared/blake3-proof/prover) for the base protocol has steps 4b and 4c, pieces, and a verifier for families that also runs as a circuit. On it, [the code for this page](../../code/zero-knowledge/hidden-selector-child-proof/) builds the cell relation with the opt-in bit, the approval circuit, the wrap, the families of Sections H and I, and merges of their proofs. Setup tests (D1), (D2) and the tests that (D4) and (D5) ask for, and it refuses two shapes, selector lengths or gate lengths under one shape field. The prover runs with seeded or with true randomness. The note tree has depth 30.

**Parameters.** On a shape with $\varepsilon\le 2^{-128}$, each added round has error $L_0/q\le 2^{-159}$. Inside the circuit, the selector takes only $4\ell+3$ words and $\ell$ product constraints, and the gate $6k+6$ words. The privacy figures after the main theorem are for the base protocol's main shape, with $n_0=48\cdot 2^{12}$ and $n_s=8$.

All cells but the one with sixteen signatures have the tree depths and the grinding of that main shape. [A script](../../code/zero-knowledge/hidden-selector-child-proof/prototype/shapes.py) gives each the least dimension that holds its largest member, and the fewest openings that keep all round errors within $2^{-128}$, by the integer certificates of the base protocol's Lemma 2a. On the shapes of the three families [it finds](../../code/zero-knowledge/hidden-selector-child-proof/prototype/shapes.out) $L_0/q\le 2^{-177}$, an error of at most $2^{-173}$ for $\alpha$, and a privacy bound below $2^{-118.7}$ for one attempt. In the table, a level is $(k,d,t,g)$, for $2^k$ rows, $t$ openings in subtrees of depth $d$, and $g$ bits of grinding, and $n_f$ is the length of the final vector. The counts are from [the program's output](../../code/zero-knowledge/hidden-selector-child-proof/prototype/counts.out).

| Proof | $\nu,n_r,n_f$; levels | Nonzero matrix entries | Calls of a 16-to-1 merge | Its proving time |
| --- | --- | --- | --- | --- |
| One scheme | 10, 51, 175; (6,12,38,18), (4,12,24,19) | 115,910 | 18,671 | 1.04 s |
| Two schemes, both inline | 11, 51, 262; (6,12,42,18), (4,12,26,19) | 175,994 | 20,767 | 1.20 s |
| Two schemes, hidden selector | As one scheme | 176,315 | 18,705 | 1.07 s |
| Four inline | 11, 51, 311; (6,12,43,18), (4,12,26,19) | 228,756 | 21,311 | 1.23 s |
| Sixteen inline | 13, 52, 142; (6,13,49,19), (4,13,29,19), (3,12,25,13) | 60,618 | 28,546 | 1.66 s |
| Hidden child | 11, 51, 321; (6,12,44,18), (4,12,27,19) | 226,364, and 195,692 under the gate | 22,583 | 1.43 s |
| Two schemes and hidden child | 11, 51, 335; (6,12,44,18), (4,12,27,19) | 289,887, and 237,900 under the gate | 22,696 | 1.47 s |
| Approval circuit | 13, 52, 552; (6,15,36,20), (5,13,26,18) | 58,816 | | |
| Wrap | 11, 50, 386; (6,16,27,20), (4,15,20,22) | 136,876 | | |

Proving times include making the witness and verifying the result. They are medians of 41 runs for cells, 15 for certificates and 9 for merges, with the variants taken in turn.

**Verifying a merge.** The verifier evaluates the whole registry, and ours builds a table of weights for each index. Each piece of a family fills an index, and with a child the circuits of the certificate fill two more, so here the families cost more. Verifying a 16-to-1 merge [takes](../../code/zero-knowledge/hidden-selector-child-proof/prototype/bench.out) 12.2 ms over ordinary cells, and 26% longer with the selector, 46% with the child and 75% with both, against 7%, 11% and 31% for two schemes, four signatures and sixteen signatures inline. Every merge further up accumulates over that registry too.

**Two schemes.** The preimage-proof signature takes 266 hash calls to verify, and the line signature 174. The five pieces hold 1.5 times the nonzero entries of one scheme, the same as both verifiers inline. That is why the selector saves little verification time.

**More inline signatures.** A cell takes 92 calls, and each preimage-proof check, with its key path, adds 271. So six checks, three to an action, come to 1,718 calls, which still fit $\nu=11$, with [47 openings](../../code/zero-knowledge/hidden-selector-child-proof/prototype/shapes.out) at the first level. Extrapolating by calls or by openings from the cells with both schemes and with four checks, we estimate 180–190 ms to prove them, against 166–175 ms with room for a child. The child therefore gains little unless thresholds above 6 are wanted.

In a single circuit the checks can share one matrix, as the children's verifiers do in a merge. We use this for sixteen. With it, two or four checks verify in 0.91 or 0.97 times the first line's time. So against the best single circuits the families' verification ratios are a tenth higher than in the cost table, and a cell with room for a child takes 2.7 times as long to verify as one with four checks. The members of our families do not share matrices.

**The child.** Accounts of 3-of-5 and 15-of-15 each spend in one cell in our tests. The approval circuit has 4,340 hash calls, and its sixteen checks share one matrix. Its proof takes 1,477 calls to verify, and the wrap has 1,541. Both use low code rates, which make them slow to prove and cheap to verify. Member 1 spends 1,059 calls on the wrap's proof, 66 on the statements, the header and the accumulation, and 92 on $\mathrm{Com}$. Of the certificate's 1.4 s, the approval proof takes 0.66 s, the wrap 0.72 s, and the checks outside the circuit 0.04 s. With both schemes the certificate takes 1.6 s and 424 MB, and has 67.1 kB.

With one scheme, the largest round errors of the approval proof and the wrap are $2^{-129.1}$ and $2^{-129.3}$, and every cell can rest on both proofs. In the heuristic sum over a tree of merges (Section F of [the base protocol's page](../short-proofs/blake3-leaf-proof.md)), they [come to](../../code/zero-knowledge/hidden-selector-child-proof/prototype/shapes.out) $2^{-109.2}$ over $2^{19}$ cells, whatever the shapes of the cells and merges. So to keep that page's margin for accounts that have opted in, both need 148-bit shapes, and not the 130 bits of its wraps. With 148-bit shapes chosen by the script's rule, the sum falls to $2^{-130.0}$, and the wrap's proof takes 1,231 calls to verify in place of 1,059. Every cell must have room for the 172 more.

**Faster shapes.** Trees that are one level shallower give higher rates. The ordinary cell then [takes](../../code/zero-knowledge/hidden-selector-child-proof/prototype/bench.out) 83 ms and 72.8 kB. Against it, proving takes 1.03–1.04 times as long with the selector, 1.28 with both verifiers inline, 1.38 with four signatures and 1.41–1.53 with room for a child, at 72.9, 81.2, 85.0 and 86.3 kB.

**The cell design's prover.** [The cell design](../systems/cell-design.md) proves its cells with variant F of [our page on pinning the last level](../recursion/pinned-folding-level.md), which makes shorter proofs. It differs from Section A in the block matrices, the trees, steps 5 to 7 and the last level of the code switching. It has the same $\Omega^C$, so steps 4b and 4c can be inserted at the same place, and Lemmas 1 and 2 hold with (D2) read for its block matrices. The other results would need Facts 1 to 4, the blocks of Section E and the two results on merging for that variant.

Two limits of that design are sized for ordinary cells. A block's stamps may take 131,072 bytes (Appendix A.9 there), which holds two unmerged wallet proofs of up to 65.5 kB, and [a wide merge](../short-proofs/wide-aggregation-level.md) of 64 cells has room for at most 1,536 verifier calls per cell. [Its ordinary cell](../../code/shared/cell-prototype/counts.out) has 59.2 kB and 1,393 calls. Scaling by the ratios in the cost table, we estimate 71 kB and 1,690 calls with room for a child, and 68 kB and 1,590 calls with four inline signatures. Both would need the two limits raised.
