# Lean lemmas for the standalone proof of a payment

`LeafLemmas.lean` proves separate algebraic steps from [the standalone proof of a payment](../../../notes/short-proofs/standalone-leaf-proof.md). They are not composed into the theorems of that page, which are argued on paper. They are stated over any field or abelian group, in characteristic 2 where an identity needs it, and over `ZMod 2` for the adder and the selection. All names are in the namespace `LeafStepLemmas`.

| On the page | In Lean | What is proved |
|-|-|-|
| Lemma 1(a), first step | `pack` | Bit equations packed with multipliers that are independent over the base field, such as the powers of $g$, cannot cancel |
| Lemma 1(d) | `adder`, `mux` | One adder bit adds correctly, and a selection with at most one selector set equals one of its five slots |
| Lemma 3(c) | `rank_degree_step` | The count of degrees that turns agreement into an identity of polynomials |
| Lemma 6, recurrences | `eq_ident`, `halve_ident`, `ring_ident` | The identities of the instance, halving and Frobenius rounds |
| Lemma 6, probabilities | `eq_round`, `halve_round`, `tail_round`, `ring_round` | The root counts of the instance, halving, tail and Frobenius rounds |
| Theorem 2, step 2 | `packed_ne_zero` | Once the coefficient of some $`\mathsf{a}_u`$ is a nonzero polynomial, the weighted sum is nonzero, whatever constant is added |
| Lemma 8, first two steps | `foldMask_onto`, `foldMask_kernel`, `foldMask_plane` | The division, the identity $h_f=0$ and the shape of the plane, without the count of dimensions |
| Theorem 3, data rows | `tails` | A row tail can give the opened entries any values, if its multiplier has no root among them |
| Theorem 3, response | `maskrows` | The triangular recursion for the response masks can be solved for every response, since its diagonal map is invertible |
| Theorem 3, pin | `horner`, `schur_inj`, `vanish_onto`, `good` | One step of the recursion, that a factor is injective if its Schur complement is, that in finite dimension the product of injective factors is onto, and that with condition (G) the pin masks reach every pin |

Three elementary facts complete the file. A nonzero quadratic has at most two roots (`quad`). A triangular map is onto if its blocks are (`tri`). An onto additive map hides any offset (`uniform`).
