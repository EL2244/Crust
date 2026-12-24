# Lemmas for the proof of hidden hash calls

`PinGadget.lean` proves the algebra and counting behind [the fast proof of hidden hash calls](../../../notes/short-proofs/hidden-hash-call-proof.md). It uses Mathlib, and its names are in the namespace `HiddenCallLemmas`. Probabilities are stated as counts of challenges in a finite field. The protocol, the hashing and Theorems 1 to 4 are not modeled, and the page argues them in full on paper.

| On the page | In Lean | What is proved |
| --- | --- | --- |
| Lemma 1 | `rigid_line_bound`, `rigid_line_unique` | The whole lemma, over any finite field: the bound on bad multipliers, and uniqueness of the fractions. |
| Lemma 1 with numbers | `pin_hidden_calls`, `pin_short_batch` | The bound is at most $2^{-131}$ at the parameters of Section H, and at most $2^{-113}$ at those of the outer commitment in [the short batch proof](../../../notes/short-proofs/short-batch-proof.md). |
| Lemma 2(a), (b) | `glue_binary_basis`, `glue_ternary_basis`, `gate_data`, `grid_complete` | Products of the $L_s$ read as the identity at 0, 1 and $\infty$. On one ternary axis, a gate's polynomial carries its three copies, and the verifier's update is right for an honest message. |
| Lemma 2(c) | `tail_roots_one`, `grid_sound` | The root count for any degree. A false claim survives a ternary round except for 4 challenges. |
| Lemma 2(d) | `glue_sum`, `glue_eval`, `glue_deg` | On one axis with nonzero weights, an unweighted inner product joins the round with no extra degree. |
| Lemma 2(e) | `grid_tensor_zero`, `grid_tensor_conj`, `gf4_mul_ands`, `grid_and_count` | The grid over GF(4) fixes the product. If the coefficients are bits, conjugate points carry conjugate values. A product in GF(4) takes three ANDs, and one AND for each fixed point with three for each conjugate pair comes to $(3\cdot 5^a-3^a)/2$. |
| Lemma 3 | `class_survives` | An entry outside a subspace stays outside it, except for as many challenges as the degree of the combination. |
| Lemma 4 | `dual_poly_identity` | $`N_{\kappa}(t)=\kappa N_1(t)`$ and $N_1(t)\ne 0$, if $t$ generates the field and $\lambda\ne 0$. |
| Lemma 5(a), (b) | `twist_identity`, `twist_bits`, `untwist_linear` | The identities of the switch, for any automorphisms and dual bases. The Frobenius powers and the trace dual are such (`frob_exists`, `trace_dual_exists`). |
| Lemma 5(c) | `twist_err`, `twist_switch`, `twist_complete` | The formula for the new error, the bound $1/\vert K\vert$ over the $\lambda_j$, and completeness. Over $\gamma$ and the $\lambda_j$ together, a false claim passes with probability at most $2/\vert K\vert$ (`twist_sound`). |
| The gadget's pieces | `gadget_expand`, `gram_dual`, `norm_exists`, `rows_link` | Pieces, $\hat{u}$ and $\bar{D}$ exist, and a combination of pinned rows is a fraction with the same denominator. |
| Lemma 6, soundness | `gadget_start`, `gadget_round`, `gadget_link`, `gadget_sound` | One statement for each step. Legal pieces make a polynomial (by way of `gadget_class`). A halving has at most 2 bad challenges. After the last one, $\bar{D}h$ differs from the folded piece, and then, if $F(\zeta)=K$ and $g'$ of degree below $k_2$ meets the check at $\zeta$, fewer than $k_2+r$ points pass, outside $H+r-1$ values of $\zeta$. The induction over the halvings is on the page. |
| Lemma 6, completeness | `gadget_complete`, `gadget_honest` | The honest $g'$ passes the check at $\zeta$, has the stated degree and passes at every point. |
| Lemma 7 | `span_rows` | The whole lemma, for 104 rows, $q=2^{16}$ and $[K:F]=8$. `foldCoef` defines the $`o_{\varrho}`$, and `span_event` bounds the event for the subspace that the proof exhibits. |
| Proof of Theorem 1 | `step_two`, `quad`, `tail_roots`, `conv_roots`, `last_expand`, `last_roots`, `last_coin`, `opened_points` | The counts of bad challenges for step 2 (whose `b` leaves out the axis $\sigma$), a halving, steps 3(b), 3(c) and 5, and the opened points. For 79 of 2,560 points and $\Theta=908$, the last is at most $2^{-121}$ before grinding. |
| Proof of Theorem 3 | `twist_pad` | For $\gamma\ne 0$, the message $m_j$ is a bijective function of its pad. |

Two more statements show that these are not empty. By `fields_exist`, there are fields $F\subset K$ of characteristic 2 with the sizes above. By `pin_tight`, the bound of Lemma 1 is met with equality by the single word $X^{k+r}$ on $k+2r+1$ points.

In the gadget, Lean writes `s` for $`X_{\mu}`$, `N` for $\bar{D}$, `g2` for $g'$ and `Lam` for the top piece of a polynomial. Its comments write `Phi` for the map $p\mapsto[p]$.
