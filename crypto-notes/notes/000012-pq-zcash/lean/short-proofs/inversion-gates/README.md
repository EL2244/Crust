# Inversion gates and local challenges: Lean

These files go with [Fast provers from inversion gates and local challenges](../../../notes/short-proofs/inversion-gates.md). They prove that the gate protocol of section B is complete, sound and hiding over an ideal commitment, they prove the round errors of one group of section E and the theorem that composes copies under local challenges, and they prove single steps of the rest. The commitment of section C, the random oracle, the simulators and the costs are argued on that page. The fields may have any characteristic unless a statement says otherwise, so the statements keep the minus signs that the page drops.

## `GateProtocol.lean` (namespace `GateProtocolRounds`)

This file states section B as one protocol, for gates of width 2 and $d_0=5$. `Rel` holds the forms of the gates and of the glue, and `Rel.Valid` says when a witness is valid. `Layout` and `Rule` are the public choices of steps 1 to 4, and neither reads the witness. Completeness and soundness assume `Layout.Good`: the nodes of $H$ and $H'$ are distinct, as are the places of the pairs in step 2, each $b_p$ and $\beta$ is a challenge of its own, and the weights of the glue are distinct monomials, none constant, that keep its degree at most 5. A `Prover` computes each message from the challenges before it, in any way, and `honest` is the prover of the page, except that it does not stop at $\eta=0$, where the page's prover must stop because $A'$ would be unmasked. `Accept` is the verifier's one question to the box.

| Theorems | What they show |
|---|---|
| `gate_complete` | For a valid witness and any pads, the prover is accepted under all challenges |
| `gate_sound` | For an invalid witness, any pads and any prover, the fraction of accepted challenges is at most the sum of the round errors of Theorem 6 |
| `gate_hiding` | For any witness and any challenges with $\eta\ne 0$, the map from pads to the prover's messages is a bijection |
| `linear_is_form`, `inversion_forms` | Every function of the cells that is linear over the base field is a form, and in characteristic 2, over the base field $`\mathbb{F}_2`$, an inversion is a gate of the relation |
| `fullRule` | The rule of Lemma 5(a), with one term for each bit position |
| `benchmark_layout`, `benchmark_sound` | At the benchmark's shape, any glue with at most 384 products and degree at most 4 in $\alpha$ has a layout, with one weight challenge for each equation. With $2^m$ terms the bound is $(86+2m)/2^{128}$ |

In `GateInstance.lean`, `benchmark_instance` meets the hypotheses at that shape: a relation of inversion gates and one glue equation has a good layout, a rule with 128 terms (`fullRule`), a valid witness and an invalid one. The benchmark's rule has 32 terms: 20 for the gates, by Lemma 5(d), which is argued on the page, and 12 that the prototype uses for the glue.

## `CharTwoInversion.lean` (namespace `InversionGateFacts`)

| Theorems | What they show |
|---|---|
| `inversion_width_two`, `sqrt_exists` | Lemma 2: inversion in characteristic 2 is two bilinear equations with a shared factor |
| `fold_const`, `fold_rand` | The two equations fold into one product: exactly, under a constant outside the base field, or with at most one bad challenge |
| `bit_weight_identity`, `onehot_iff`, `T_error`, `read_entry`, `read_linear` | Lemma 3: the one-hot test, its error, and reads from a public table |

## `HalvingStep.lean` (namespace `GateProtocolRounds`)

| Theorems | What they show |
|---|---|
| `halve_err`, `halve_round`, `halve_sound` | Lemma 4, for one round and for many |
| `bitsum_terms_le_bits`, `bitsum_foldN`, `bitsum_reduction_sound` | Lemma 5(a) and (b), and the soundness of step 4 |
| `top_round`, `skip_sound` | The round errors of the top challenges and of step 1 |
| `shared_weight_cancels` | Two glue equations under one weight can cancel |
| `eta_round`, `rho_round` | The two rounds of step 3 |
| `transpose_linear`, `lambda_round`, `theta_round` | Lemma 5(c), and the two rounds of step 5 |
| `mask_map_uniform` | The rank step of Lemma 9, with the shape of the rows as a hypothesis |
| `nonce_count_full` | The error of the last challenge, under the hypothesis that acceptance fixes it in at least $d$ positions |
| `nonce_count_price` | The arithmetic behind the price of skipping 12 of 42 corrections: the inverse of the chance lies between 233 and 236 |
| `cache_hash` | The tag of Lemma 11, for two fixed tables |

## `ZeroBitTest.lean` (namespace `LocalChallengeSteps`)

`RBR` is Definition 1 for a fixed statement. Its extractors are arbitrary functions, with no bound on their running time. In the game `win`, a prover can return to any state that it has reached, and it wins if it is accepted before some message hands the extractor a witness.

| Theorems | What they show |
|---|---|
| `compose`, `compose_extL` | Theorem 12, without its claim about space, and with all last messages sent at the end. The last extractor tests the outputs of the copies' extractors and returns one of them |
| `sr_bound`, `local_challenge_bound` | The resulting bound in the game `win` |
| `product_attained`, `last_retries` | One query can win with the product of the last errors, and every further query counts |
| `inner_errors_add` | In an example protocol with inner error $e$, a prover that tries each of $G$ copies $q$ times wins with probability $(1-(1-e)^q)^G$ |
| `zero_bit`, `zero_bit_aes_field`, `zero_bit_needs_bit` | Lemma 14, and its failure if the zero bit is not a bit |
| `lin_hash`, `mask_bij` | The error of a keyed linear hash, and the shape of the bijection in Lemma 15(c) |

## `OneGroup.lean` (namespace `LocalChallengeSteps`)

This file states one group of section E as a box protocol. `Data` holds the affine maps $s'$, $t'$ and $\mathsf{b}$, the mask $m$, the family of keys and the layouts, and `Data.Check` is the verifier. The fields have characteristic 2, the family of keys has no repeats, the layouts are injective and $\mathsf{x}\ne 0,1$. Soundness also assumes at most 8 trees, and elements $`e_{ji}`$ that give different challenges different values of $D$. The AES circuit is not written out: a vector is valid if the error array `Data.er` vanishes on it.

| Theorems | What they show |
|---|---|
| `Data.second_check`, `Data.oneGroup_complete` | Lemma 15(a) |
| `Data.oneGroup` | Lemma 15(b), with the extractor that tests the vectors of the full trees |
| `Data.nine_groups` | Eight groups of 8 trees and one of 5 under local challenges, with $2^{136}$ values for each element of a first key and $\vert K_2\vert=2^{128}$: the bound in the game `win` is $q_i/2^{128}+q_l/2^{129}$, for $q_i$ inner and $q_l$ last queries |
| `data_exists`, `merge_exists` | The fields, keys, layouts and elements $`e_{ji}`$ exist at the sizes of section E |

In the comments, a *coin* is a challenge and a *lane* is a glue equation.
