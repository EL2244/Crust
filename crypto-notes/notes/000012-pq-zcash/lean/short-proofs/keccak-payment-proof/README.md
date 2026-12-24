# A Keccak payment proof with sixteen challenges: Lean

`HintedChiEquations.lean` proves the algebra and the counting in single steps of [the proof](../../../notes/short-proofs/keccak-payment-proof.md). All names are in the namespace `KeccakPayment`. Bits are in `ZMod 2`, and the protocol's steps are over a finite field $K$, of characteristic 2 where that is needed. `Bd K p k` says that `p` holds with probability at most $k/|K|$ over uniform challenges.

| On the page | In Lean | What is proved |
| --- | --- | --- |
| Lemma 1 | `chi_hint_equations`, `hint_equations_cover` | The seven equations hold exactly when $b=\chi(a)$ and both hints are right. They are linear in $a$, and every product has a factor among $b_0,b_1,b_3,b_4$. This $\chi$ is the step of FIPS 202 in [note 000014](../../../../000014-standards/) (`chi_standard`) |
| Section B | `two_rounds`, `two_rounds_deg` | Two rounds form one system of degree 2, for any linear layer |
| One hint is not enough | `one_hint`, `one_hint_comb`, `three_tight` | No hint bit, whatever function of the row it is, writes four bits of $a$ as a quadratic in $b$ plus the hint times an affine form. Nor does it write in this form all the sums in a list of sums of bits that determines $a$. A cubic hint reaches three bits |
| Lemma 2 | `polar`, `copies_claim`, `phi_root` | The two identities, over any commutative ring of characteristic 2, and the root count for the basis $\varphi$ |
| Lemma 3 | `lau_mid`, `lau_eval`, `laurent_sound` | A step of radix $N$ is complete, and has error at most $(2N-2)/\vert K\vert$ |
| Theorem 4, step 1 | `syndrome_uniform`, `step_one_bits` | For one set of columns with a nonzero syndrome, the six sums are uniform, and their image hits a given value with probability one over the size of the mask space. In both parameter sets, $\binom{n}{177}2^{-8\kappa}\le 2^{-132}$ |
| Theorem 4, steps 2–5, 10 and 13 | `packed_word_bound`, `hint_fold_bound`, `bivariate_fold_bound`, `univariate_fold_bound`, `ratio_check_bound`, `transpose_bound` | The root count for each step's error polynomial |
| Theorem 4, step 16 | `step_sixteen_bits` | Each ratio of binomials in $`\varepsilon_{16}`$ is at most $2^{-117}$ in the main set and $2^{-119}$ in the faster set |
| Step 6 of the protocol | `chi_cover` | Three pairs cover the products of the forward $\chi$ |
| Lemma 6 | `two_round_rank_free`, `two_round_view`, `two_round_uniform`, `two_round_hides` | The weight rows of the data are independent for all but at most 29 values of the diagonal weight, and `two_round_rank_layout` is the case of the page's layout. Given independence and $r\ne 0$, the reachable views are exactly those that pass the checks, they are equally likely, and data rows with the same claim give the same distribution |
| Theorem 7 | `triangular`, `columns` | The shape of the two bijections: a triangular map from masks and pads to messages, and interpolation from seeded values to opened values |
| Lemma 8 | `two_round_causal`, `run_unique`, `causal_law` | The simulator may choose the top of $y$ last. If each message depends only on earlier challenges, and the challenges are functions of the transcript so far, each party has one run, and equal probabilities at fixed challenges carry over, outside a given set of transcripts |
| Lemma 9 | `table_check_test`, `table_check_sound`, `table_check_game` | The host holds the tags of every table and chooses each session from them and from earlier outcomes. With uniform keys and pads, the outcomes of $S$ sessions equal those of `idealTest`, which reads no secret, except with probability $3S/\vert K\vert$ |

By `unblinded_check_fails`, the check without its blinding vector loses this game in one session: for every $c$, some changed table gets a different outcome from the ideal one under all keys and pads.

The statements are separate, and are not composed into the protocol. Hashing, extraction, the PRF, the passage from syndromes to polynomials in step 1, the root counts of steps 6 and 16 and the payment's constraints are not modeled.
