# Lean proofs for the seeded pin

These files check the pin, the evaluation gadget and the masked opening of [the seeded pin](../../../notes/short-proofs/seeded-polynomial-pin.md), over finite fields of any characteristic and in the monomial basis. They import `StratifiedQueries` from [ligero-polynomial-challenges](../ligero-polynomial-challenges/). The page's field $K$ is `B2` here, its threshold $`A^{*}`$ is `As`, and its second mask $p'$ is `m`.

## The pin

In the namespace `SeededPinCounts`, `pin_sharp` is the bound of Theorem 1, stated as a count of bad seeds, and `pin_unique` is the uniqueness of the fractions. `pin_prob` is the weaker form of the bound, as a probability over seeds from the whole field. It gives $2^{-128}$ at the six shapes of the page's prototype (`OneTreeOpening.weak_form_shapes`). Its right side exceeds 1 at the eight sets of Section G (`weak_form_sets`), whose figures rest on `pin_sharp`. `bad_zero` exhibits bad seeds.

| On the page | In Lean |
| --- | --- |
| Lemma 1 | `Sol.cross`, `Sol.dvd` |
| Lemma 2, here the "three-point lemma", over an infinite extension field | `three_points` |
| Lemma 3 | `seed_countG` |
| Lemma 4 | `extend`, `count_rigid` |
| The proof of Theorem 1: the bound for a rigid combination, and the descent to $B$ | `pin_comb_sharp`, `descend` |
| Remark 2, that Lemma 2 needs $k+3r$ points | `three_points_tight` |

## The gadget

In `EvaluationGadget`, `eval_gadget_sharp` is the soundness of Theorem 2, with its errors summed, for radices whose product is exactly $\mu$. The round polynomials are sent whole and checked. Its steps are `step_init`, `fold_round_sound` and `final_checks_sound`, and honest rows pass them by `fold_round_complete` and `final_checks_complete`. `OneTreeOpening.gadget_complete` joins these two for the whole gadget, and `round_format` shows that the page's shorter round messages determine the same values. The four parts of Lemma 7 are `gen_of_gates`, `gen_of_split`, `hint_eq` and `hint_free`, without the count of generators.

## The opening

In the namespace `OneTreeOpening`, `opening_sound_sharp` bounds the total error of the pin and the masked opening, as an interactive protocol, for a linear claim that is any function of the seed and of independent challenges. It counts the runs in which $g$ has degree below $k+r$, as the format requires, the verifier accepts, and no rows meet the claim (`Extracts`). The steps of Theorem 3 are `after_g`, `rbr_row`, `rbr_b`, `gadget_query_bound` and `rbr_query`. The decoder and the composition with a claim reduction are proved on the page.

Four statements fix the meaning of this game.

- `opening_complete` and `pin_complete`: for any honest rows and true claim, the honest $g$ agrees everywhere, and the verifier, which rejects $b=0$, accepts with probability $1-1/|F|$ times the probability that the queries fall in the agreement set.
- `running_example`: at the page's running example, with its fields, radices, strata and pad rule (`par_exists`), the error is at most $2^{-108}$ before grinding, and honest rows pass with probability $1-2^{-128}$.
- `false_claim`: for $`A^{*}\ge k+2r+1`$, honest rows with a false claim do not meet `Extracts`.
- `g_check_needed`: at the parameters of the running example, take words that are 0 on 8,872 of each stratum's 17,745 points and 1 on the rest. If the queries do not check $g$, one linear claim on these words is accepted with the value 0 and with the value 1, each with probability at least $2^{-14}$. On no set of points do rows meet `Extracts` for both values, so whatever $g$ was sent, one of the two claims has no rows.

## Hiding

In `SeededPinCounts`, `Chal.wi_open` is the bijection of Theorem 4, which changes the prover's randomness and keeps the view, and `Chal.leaf_unif` says that a leaf is uniform. The bijection assumes the event Good, which `good_ex` meets in a toy case and whose probability is bounded on the page. It also assumes that both tables give the same folded claim, net of the true round messages. The view determines that quantity (`Chal.view_claim`), so the hypothesis is needed, and `OneTreeOpening.endClaim_eq` shows that it is a public multiple of the claim's value. The view is modeled apart from the verifier of the opening, and the two are joined on the page.
