# Lean for binding a long string by spot checks

These files prove the cores of the attack, and the binding of the cascade for deterministic attackers, in [How many hash calls must be checked to bind a long string](../../../notes/short-proofs/spot-check-binding-calls.md). A producer makes one call to each of many random oracles, and a checker tests a few of the calls, picked by a later challenge. Oracles are uniform functions on finite types. The names below are in the namespace `SpotCheckBinding`.

The comments call Lemma 2 the *view lemma*, Theorem 1 the *tilt theorem*, Lemma 5 the *pinning lemma* and Theorem 5 the *window theorem*. A *coin* is a batch challenge, a *causal prover* is a producer, and `sup_s` is $\Sigma_s$. In the cascade, a *string* is a transcript $z$, and the *premise* of the window condition says that a window is loose.

## The attack

The concrete model has one alphabet for all answers and measures entropy in nats. It does not model the binding game or count queries. The attacker is a *resampler*, which draws each answer from the view, the part of the transcript drawn so far and a fresh uniform answer of the oracle. `CausalProverAttack.succ` is its probability of fitting the view, being right on the checked calls and escaping the lists. The function $\psi$ may be any nonnegative concave function that satisfies Lemma 1.

| On the page | In Lean | Scope |
|-|-|-|
| Lemma 1 | `PosteriorCoupling.maj_add` | For $\psi(d)=d+1/\mathrm{e}$ nats, the term 0.531 in bits |
| Lemma 2(a) | `KeepingAttackCore.deficiency_sum_bound`, `CausalProverAttack.deficiency_sum_concrete` | Abstractly, and in the concrete model |
| Lemma 2(b) | `CausalProverAttack.deficiency_locality` | In the concrete model |
| Lemma 2(d) | `CausalProverAttack.list_prob` | For lists that are fixed by the view |
| Lemma 2(e) | `PosteriorCoupling.coupling`, `PosteriorCoupling.accept_bound`, `CausalProverAttack.majorizing_kernel` | The coupling, and the probability that the redrawn transcript passes |
| Theorem 1 | `KeepingAttackCore.tilt_bound`, `CausalProverAttack.resample_bound` | For any producer and oblivious checks, some kept set passes with probability at least $\omega^{v-1}/2$ minus the list term, given the conditions on $m$ and $\kappa$ |
| Theorem 1, closed form | `CausalProverAttack.hm_ok` | The condition on $m$ holds at $\omega=1/B'$ and $m=1/2$, when $B'$ is at least 100 nats |
| Theorem 1, the entry 18 | `CausalProverAttack.seventeen_calls` | For 768-bit inputs, at most 16 checks besides the last, $M\ge 2^{19}$ and lists of density $2^{64-M}$, some resampler that keeps at most 680 calls succeeds with probability at least $2^{-103}$ |
| Theorem 2 | `IndependentCoinFloor.cost_bound` | The display without the cap at $R$, with the bounds from Lemma 2(a, e) as hypotheses |
| Lemma 3 | `IndependentCoinFloor.coin_accept_bound`, `IndependentCoinFloor.side_condition` | On a finite probability space, under the lemma's condition on $x$. The condition holds at $N=2^{\lambda'-8}$ and $A=\lambda'-1.049$, for $12\le\lambda'\le 170$ |

Two theorems test the model. By `CausalProverAttack.weights`, the weights in `succ` add up to 1 and leave the oracle's answers uniform, whatever the resampler. By `CausalProverAttack.chain_resists`, if a kept point reveals a checked answer, no resampler succeeds with probability above one over the size of the alphabet.

## The cascade

| On the page | In Lean | Scope |
|-|-|-|
| Lemma 4 | `CascadeBinding.supF_antitone`, `CascadeBinding.pinned_mono`, `CascadeBinding.maxplus` | The three properties of the potential |
| Lemma 5 | `CascadeBinding.pinning_bound`, `CascadeBinding.pinning_bound_concrete` | With at most $2^{65}$ strata and database entries of at most 1090 bits, for all but a $2^{-1000}$ fraction of the maps, every database of size $Q'\le 2^q$ pins at most $16(Q'+1)$ transcripts |
| The claim in Theorem 5's proof | `CascadePassMoment.claim` | The moment bound on the pass probability |
| Theorem 5 | `CascadeBinding.window_bound`, `CascadeBinding.window_bound_concrete` | Under the window condition, `CascadeBinding.WindowCondition`. The first assumes a bound on the number of pinned transcripts, and the second assumes good maps, at $q=128$ and $C=640$ |
| Main theorem, clause 3 | `CascadeBinding.cascade_binding` | For 768-bit inputs and a shape that meets the window condition, with fewer than $2^{32}$ strata of 1 to $2^{32}$ calls and at most 256 bits, all but a $2^{-1000}$ fraction of the maps are `Binding` |
| The 13 shapes (Section F) | `CascadeBinding.Shape65.window`, `CascadeBinding.Shape65.binding`, and the same names for 34, 37, 39, 42, 43, 45, 47, 49, 50, 52, 58 and 73 | The shape with that number of checked calls meets the window condition at its level, for every $M$ up to 6,300 above its power of two. So all but a $2^{-1000}$ fraction of its maps are `Binding`, with no hypothesis left but 768-bit inputs |
| Single calls (Section F) | `CascadeBinding.single_calls` | $J$ strata of one call with 134-bit digests meet the window condition at every level, for $M\le 636J+432$ |

**The game** (`CascadeGame.lean`). An `Attacker` is adaptive, computationally unbounded and deterministic. It commits at fixed times, and sees a fresh batch challenge after each commitment. It is `Charged` with $Q$ if it asks at most $Q$ points, commits at most $Q$ distinct transcripts, and has asked the last point of each by the time it commits. `lists` holds the pairs $(\beta,u)$ of the transcripts that are pinned when $\beta$ is first asked, and the attacker `Wins` if a batch passes its challenge with a member outside them. `Binding` says that for $Q\le 2^{128}$ the lists have at most $16(Q+1)$ members, and that the attacker wins with probability at most $(17Q+16)2^{-133}+N2^{-\lambda'}$. The oracle of the last call is left out, so its check is dropped and its answers are not seen. The page extends the result to randomized attackers who see them.

Four theorems test the game. A list depends only on the run up to the first asking of its point (`lists_fixed`), every string has a transcript that passes every challenge (`honest_passes`), and a shape with no strata is not `Binding` for any map, at any level $\lambda'\ge 1$, once $M>566$ (`no_strata_loses`). At every shape, the attacker that asks one point and commits one transcript is `Charged` with 1 (`commitOne_charged`).

**The checker** (`WindowCheck.lean`). For $\theta=a/b$, `table` bounds $\Sigma_s$ and the moment of a stratum at every count, in integers (`table_covers`). The machine `knapsack` combines the tables exactly, and `lagrange` with a multiplier. `Done.next` and `Done.zero` turn a successful run into the window condition at the windows that it closes. The files in `Shapes/` are written by [certificates.py](../../../code/short-proofs/spot-check-binding-calls/certificates.py) from the page's list of shapes, and the kernel runs the machines by `decide +kernel`. A file takes between 20 seconds and 7 minutes on one core, and all 13 take about half an hour.
