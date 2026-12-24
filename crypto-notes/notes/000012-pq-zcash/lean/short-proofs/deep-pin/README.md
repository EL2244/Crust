# The deep pin in Lean

In [the deep pin](../../../notes/short-proofs/deep-pin.md), one long out-of-domain value singles out a fraction from the list near a Reed–Solomon word, and random linear maps check that value and a final claim together. These files prove a form of that page's Theorem 1, its block fold, and the completeness and knowledge soundness of a close variant of its oracle proof. They import modules from [`ligero-polynomial-challenges`](../ligero-polynomial-challenges).

| On the page | In Lean |
| --- | --- |
| Lemmas 1 and 2, as Theorem 1 uses them | `DeepPin.pinBound` |
| Lemma 3(a), the number of candidates | `DeepPin.class_card`, `DeepPin.class_card2`, and their minimum `DeepPin.class_cardm` |
| Theorem 1, for any pin challenge that meets the two collision bounds of `DeepPin.PinGen` | `DeepPin.deep_pin_sound` |
| Those bounds for uniform $\varphi$, and for the powers of Remark 1 | `DeepPin.pin_uniform`, `DeepPin.pin_powers` |
| Lemma 4, with any monic polynomial in place of $X^{k_2}$ | `Fold.fold_step` |
| Completeness of the block fold and of the protocol | `Fold.fold_complete`, `Fold.sstar_honest`, `DeepPinKnowledge.dp_wins` |
| Theorem 2, and the uniqueness of the extractor's output | `DeepPinKnowledge.dp_doomed`, `DeepPinKnowledge.ker_unique` |
| The pin and projection errors of 25 parameter sets | `DeepPinRows.lean`, such as `DeepPin.r_128_32_25` for profile P1, budget $2^{32}$ and $\nu=25$ |
| The running example, sound and complete | `RunningExamples.dp_running` |

The model is the interactive protocol, against a prover that may resume from any transcript it has reached. Hash functions and running times are outside it. `DeepPinKnowledge.dp_r1cs_sr` bounds the knowledge error for R1CS by the number of the prover's moves times the largest round error, with a whole number of grinding bits in each round. `DeepPinKnowledge.dp_gkr_sr` does the same when layered sumchecks replace the zerocheck.

The Lean names call a parameter set a *row*. `DeepPin.row_of` certifies one by a computation in the kernel, and `DeepPin.RowU.pinOK` and `DeepPin.RowP.pinOK` turn the certificate into the conclusion of the pin theorem. `DeepPinKnowledge.row_sr` carries it on to a knowledge error. The computable bound is looser than the page's full sum, so 11 of the 25 sets are certified as they are, and 14 with a pin that is 1 to 4 symbols longer.

`RunningExamples.lean` builds the fields and the points $\zeta_j$ for the running examples of this page and of the polynomial test, and proves each complete and sound, at $0.7071\cdot 2^{-128}$ and $0.7072\cdot 2^{-128}$ per move (`dp_running`, `rot_running`). Both hold for any descent with the interface `Desc`, which `Desc.step` builds (`towerDescent`), and the second for any extractor with `IsExt`. The last round grinds a whole number of bits, 29 and 27. `pin_running` meets all hypotheses of `deep_pin_sound` at the first example. `DeepPin.rowP_running` certifies the same set for the challenge of Remark 1, and `DeepPin.shorter_pin_fails` shows that the same certificate fails for a pin one symbol shorter.

`BrokenVariants.lean` leaves checks out. If either check on $h$ is dropped, or either check on $z'$ in the polynomial test, then a statement with no witness is accepted by a prover that only repeats each move until the grinding bits are zero, and with certainty if nothing is ground (`dpM_broken`, `rotM_broken`; `no_witness` gives constraint systems over bits that have no witness). This holds for any descent in which every claimed value has passing messages (`Pass`), as in those that `Desc.step` builds. For the two running examples, with the descent along the tower, such a prover wins with chance at least $1/2$ in $2^{40}$ and $2^{38}$ moves (`dp_running_broken`, `rot_running_broken`). For a pin that reads nothing, the pin theorem's conclusion fails (`no_pin_fails`).

## Differences from the page

The conclusion of `deep_pin_sound` is that each answer $y_0$ singles out one fraction, as in the last sentence of Corollary 1. Two of its constants are larger: $2\mu$ for $1.62\mu$, and $n^2/2$ for $\binom{n}{2}$. The challenges $\xi$ and $\zeta$ are drawn among elements of full degree, the positions are drawn as a set of $q$, the descent is written with traces, and $\bar{p}$ is a minimal polynomial.

Some letters differ too. Lean's `κ` is the page's $d=k-1$, `σ` is the norm $s$, `b` is $k_2$, `m+1` is $k_1$, and `G` is $F^{\eta}$.
