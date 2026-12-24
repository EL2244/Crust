# Lean for the lower bounds on openings, one-time signatures and unions

These files prove single steps of [the lower bounds](../../../notes/signing/opening-signature-floors.md), each in a finite probability model of its own. The theorems as a whole are proved on paper. Where a step needs a fact about views, or the naming or dilution lemma, it takes that fact as a hypothesis.

## Flags and naming

[MembershipFlags.lean](MembershipFlags.lean), in the namespace `OracleFloors.VilleFlags`.

| Theorem | What it proves |
|-|-|
| `silent_answer_mass` | Lemma 5(a), the probability of an answer followed by silence. |
| `flag_bayes_step` | The part of Lemma 5(b) that concerns an ask. |
| `flag_step_moment`, `ville`, `flag_step_tail` | Lemma 5(c) under condition (F), which is `Cond`, with Ville's inequality for finite adapted runs. |
| `cond_three_half` | Lemma 5(d) for the pair $(3,1/2)$. |
| `marked_steps_factor` | A path with at most $r$ marked steps costs a factor of at most $x_0^r$. |
| `naming_union_markov` | The union bound and Markov's inequality in step (a) of Theorem 1, with the moment bound as a hypothesis. |
| `block_density_ratio` | The ratio between the tilted and nominal processes over one block, in Theorem 1. |
| `late_marks` | An example with three worlds, in which a mark that is set after its step gives the moment $17/16$ in place of 1. This is why step (a′) needs marks to be fixed in advance. |
| `closed_form_params` | The choice of parameters in Corollary 2, outside the setting of remark (ii). It has $`\Lambda\le\Lambda^{*}`$, which gives condition (2) of Theorem 1. It meets (1) or (1′) if the matching conclusion of the corollary fails, and (3) under the corollary's condition on $k$. It fits in $T$ queries, and has a success bound above $\varepsilon$. |
| `closed_form_page` | An instance of `closed_form_params` at $N=2^{13}$, $q=2^{10}$, $z=2N+2q$, $T=2^{125}$ and $\varepsilon=T/2^{128}$. The hypotheses hold, and it gives (1) for $\mu'=847$, and (1′) with $D=1$ for $\mu=191$. |
| `closed_form_rounds_end` | For $\varepsilon=T/2^{128}$, $N\ge 2^{13}$, $q\ge 128$, $z\ge 2N$ and $D\ge 1$, the lower bound on $\mu$ in the second case of Corollary 2 is below 241. So that case rules out no proof for a value of 241 bits or more. |
| `unforced_sets_sum` | The sum over sets of unforced catches in step (a) of Theorem 7. |

## Closures and retries

[FirstPassEvents.lean](FirstPassEvents.lean), in the namespace `OracleFloors.RetrySums`.

| Theorem | What it proves |
|-|-|
| `closure_tail` | The tail bound of Lemma 2, from the recurrence in its proof. |
| `retry_sum` | The sum in Lemma 4, with the bound for a single retry as a hypothesis. |
| `stopping_bound_general`, `stopping_bound` | That sum, without the events $B_s$, carried over to a tilted process. The bound for a single retry and the ratio between the processes are hypotheses. |
| `retry_pass_bound` | Step (b) of Theorem 1, under hypotheses of the same kind. |
| `success_sums` | The success bounds $13/64$ and $(7/64)K2^{-\Lambda}$, from the inequalities of steps (a) to (c). |
| `stop_accounting_shape` | The algebra that collects the settings of Theorem 6 into one bound on the advantage. |

## Budgets

[InformationWeightMoments.lean](InformationWeightMoments.lean), in the namespace `WeightMoments`.

| Theorem | What it proves |
|-|-|
| `moment_tail_bound` | Lemma 7(a). The posterior formula of Lemma 1 and the bound $\mathbb{E}[\Pi/\Xi]\le 1$ are hypotheses. |
| `budget_bound` | That bound on $\mathbb{E}[\Pi/\Xi]$, given Lemma 1's formula for the probability of a view, and reference weights of total mass at most 1. |
| `guess_bound` | Lemma 7(b) for fixed public data, given the bound on the joint distribution. |
| `catch_jensen` | The convexity step for catches in Theorem 6. |

Soft planting for a fixed view is proved in [the folder for coupled short tags](../../sets/coupled-short-tags/).
