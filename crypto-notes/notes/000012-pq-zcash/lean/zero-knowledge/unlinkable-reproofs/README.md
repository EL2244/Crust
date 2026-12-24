# Lean for unlinkable re-proofs

This folder formalizes the main text of [Unlinkable re-proofs for any hash](../../../notes/zero-knowledge/unlinkable-reproofs.md). Its central theorems are that an interactive oracle proof (IOP) compiled with coset leaves is statistically witness indistinguishable for every hash (`wi_game_bound`), and that re-proofs of one statement are unlinkable (`circuit_wi_rows`). The bounds are small only when salts are far longer than digests. Both theorems assume (PWI), universal keys and true randomness, and the second also condition (S) on the circuit and valid inputs, whose children pass Check. The folder also has a recursive circuit that meets the hypotheses, and the protocol of Appendix F. The Lean for the other appendices is in [a folder beside this one](../statistical-unlinkability/).

Start with the definitions in `Reproof/Model.lean`, `Reproof/TreeHedgeModel.lean` and `Reproof/CircuitModel.lean`. The theorems of the table are stated in `Reproof/Statements.lean` and `Reproof/ShownLeakStatements.lean`.

| Result | Lean | Scope |
|-|-|-|
| Lemma 1 | `run_transcript_iff`, `pwi_adaptive_law` | |
| Lemma 2 | `keyedLeafBound` | `hankel_universal` shows that Hankel keys are universal. |
| Theorem 3 | `wi_kl_bound_form`, `wi_game_bound`, `wi_shared_key_form` | Shifts may be left out only if all leaves are uniform and in the first round. `wi_nonce` adds a public nonce. |
| Proposition 4 | `encode_preserves_rbr_form` | The round errors, without the query count or the clause on BCS. |
| Theorem 5 | `shown_leak_hashes`, `shown_leak_collision`, `shown_leak_support_form`, `shown_leak_subtrees` | The shown positions are fixed. `shown_leak_compiled` ties (a) and (b) to the compiler with whole records shown; (c) has its own model. |
| Theorem 6 | `tree_replace_bound`, `tree_replace_game`, `tree_replace_rounds` | `tree_replace_compiled` composes it with Theorem 3, for one sealed round whose challenges read only the root. |
| Proposition 7 | `attempt_leaf_hiding` | For an abstract attempt. |
| Theorem 8 | `salt_uniform_form`, `salt_attempt_bound_form` | For abstract single attempts. Part (a) is the uniformity of the draws. Part (b) takes the one-attempt bounds of Theorems 3 and 6 as hypotheses, with finite inputs and commutative groups. |
| Lemma 9 | `accumulate_holds`, `accumulate_output_kl`, `false_sum_total`, `pad_collision_split` | |
| Theorem 10 | `circuit_wi_rows` | `circuit_wi_own_pads` gives each attempt its own pad, and `circuit_wi_generator` adds the tree generator. Both take $R$ to be the cap, and omit the clause that outputs pass Check. |
| Proposition 11 | `derive_sd_bound`, `descent_step_count` | |
| Theorem 12 | `unique_preimage_bound`, `branch_wi_closed`, `branch_game`, `branch_sim_valid` | For any guard that the simulator's input passes. Part (c) takes the bound of Theorem 10 as a hypothesis. With the prototype's guard, the branch has the form of Appendix E (`branch_overrides`). |
| Lemma 13 | `correlated_agreement_form` | |
| Theorem 14 | `sealed_complete_pwi`, `sealed_unique_decode`, `sealed_decode_rbr` | `instance_wi` and `instance_tight` apply Theorems 3(b) and 5(a) to this IOP. |

## The model

A distribution, called a `Law`, has finite support, and a key is an additive map between abelian groups. The adversary is a randomized function of the classical history. An adversary with a private state, classical or quantum, induces such a function, namely the distribution of its next request given the history, and that step is argued on the page. Running time is outside the model: a simulator is a distribution that is shown to exist, and the extractor is unique decoding.

Condition (S) enters as the shape of `Circuit`, whose blocks are functions of the arguments listed in (S), and as the hypothesis that the IOP's relation holds wherever `Rstar` does, for advice whose key and shift the prover can draw (`Drawable`). The inputs of the accumulation block may be any functions of the statement and the advice, so every `Circuit` with multilinear weights has such a block (`Circuit.plainBlock`). The theorem therefore constrains what the relation accepts, and not how gates compute it.

## The prototype's sizes

`Reproof/Parameters.lean` fixes the sizes of Section 7: 64-bit words, 256-bit digests, 576-bit salts, $56\cdot 2^{12}$ leaves and at most four attempts.

- `Layout.forest` is the tree generator, with 448 trees of arity 8, polynomial pools and Hankel keys. It meets the hypotheses of Theorem 6 for 56 openings (`forest_ok`), and its salts are a function of 191,024 uniform bytes (`forest_seed`).
- For any IOP with (PWI) on these leaves, with a universal key, uniform salts, and shifts as in the row for Theorem 3 (`Draws`), the advantage in Game WI is at most $2^{-149.5}\sqrt{Q}$ (`wi_at_sizes`). With the generator it is at most $2^{-148.5}\sqrt{Q}$, for one sealed round with at most 56 openings, whose challenges read the digests only through the root, in the game that shows the final proofs (`tree_at_sizes`).
- `circuit_wi_hedged` composes Theorems 10, 6 and 8(a), for attempts that each have their own pad, key and public nonce. At these sizes, and under the same conditions on the round, the openings and the challenges, it gives $2^{-148.5}\sqrt{Q}$ in Game UL (`ul_at_sizes`). `circuit_wi_cloned` is the same composition with Theorem 8(b). Both assume that an attempt is a function of its input and of one uniform group element.

`Reproof/Instances.lean` shows that the hypotheses can be met at these sizes. `ligero_at_sizes` applies both bounds for Game WI to the IOP of Theorem 14 with leaves of 54 words, and `ligero_sizes_exist` gives a relation of that size with several witnesses. `example_ul_sizes` satisfies the hypotheses of `ul_at_sizes`, and `example_branch` those of `branch_wi_closed`, under either guard of Section 5 (`example_guards`). These use a circuit with one slot, which carries its child's claim without verifying the child's proof, and an IOP that seals its witness and opens nothing. So they illustrate hiding only.

## The recursive circuit of Section 6

The definitions are in `Reproof/RecursiveProgram.lean`, `Reproof/RecursiveMatrix.lean` and `Reproof/RecursiveCircuit.lean`, and the theorems in `Reproof/RecursiveStatements.lean`. The field is prime, so that additive keys are linear. The hashes and $\Phi$ are any programs of products, and the query hash takes its values in $L$. Keys are uniform matrices, and a proof lists all $N$ digests.

- The witnesses of the matrix $M$ hold exactly the wire vectors that satisfy the circuit (`matrix_faithful`, `program_faithful`). The table $\mu$ is the matrix of the whole circuit, and `Rstar` is its relation (`recursive_relation`).
- Check is the compiled verifier together with the test of $y$ (`recursive_check`, `verify_accept`).
- The null triple passes Check, and so does the first attempt on every valid input (`recursive_complete`). With a $\Phi$ that adds statements, fresh inputs, re-proofs and merges are valid (`recursive_tree`), and one statement has both a fresh input and a re-proof (`recursive_two_inputs`).
- `recursive_unlinkable` is Theorem 10 for this circuit, and `recursive_rbr` is Theorem 14(b) for its IOP. Soundness of the compiled verifier is outside the model.
- Programs for the two blocks exist when a count of products fits (`recursive_exists`). It fits at $t=281$, $\lambda=2^{20}$, $N=16\lambda$ and $\kappa=2^{18}$, with digests of two elements, salts of four, statements of at most $2^{10}$ and private data of at most $2^{20}$ (`Par.Large` has all the sizes), if each hash spends at most 75 products on each element that it reads or writes and $\Phi$ at most $2^{30}$ in all (`recursive_large_fits`). There, over a field of at least $2^{192}$ elements, the advantage for $Q\le 2^{64}$ and the round errors are at most $2^{-128}$ (`recursive_large`). `recursive_closed` gives such parameters over the field of $3\cdot 2^{201}+1$ elements. `recursive_instance`, in `Reproof/ClosedInstances.lean`, fixes toy hashes (fifth powers of affine forms, not collision resistant) and a $\Phi$ there, with a fresh input and a re-proof of one statement, and meets the hypotheses of Theorem 10. The same file has instances of `program_faithful`, `tree_at_sizes`, `circuit_wi_cloned` (on the one-slot circuit) and the three bounds of Theorem 5.

## The protocol of Appendix F

`Reproof/ProtocolDefinitions.lean` defines the relation, steps 0 to 10 and Good, with dot-product lanes and the partial cube, for arbitrary matrices and lanes. The powers of $\alpha$ in step 4 are parameters, apart from the first three. The vector $f_1$ is sent in the clear. The theorems are in `Reproof/ProtocolStatements.lean`.

- Lemma F.1 is `protocol_claim`, `weights_public` and `protocol_supports`, and the verifier accepts honest provers (`protocol_complete`). `protocol_pads` counts the pads.
- Theorem F.2 is `protocol_hides`. Good holds for some challenges if $n_r\ge 8$ and one of $\mathsf{A}$, $\mathsf{B}$, $\mathsf{C}$ is nonzero (`protocol_good`), and cannot be dropped (`protocol_needs_good`).
- `protocol_wi` is Theorem 3(b) for every shape. At the two-slot shape, with a nonce, the bounds above hold in Game WI (`two_slot_wi`, `two_slot_tree`). They also hold in Game UL under the hypotheses of `ul_at_sizes`, for any circuit whose computed wires form a valid table at every key and shift that the prover can draw (`two_slot_ul`). The one-slot circuit meets those hypotheses, with the protocol run on one fixed statement and any tables that are valid for it when the pad's key is a Hankel matrix (`two_slot_ul_instance`).
- The shape exists over $\mathrm{GF}(2^{64})$ and $\mathrm{GF}(2^{192})$, with the prototype's powers of $\alpha$ and a small circuit that has two witnesses for one statement (`two_slot_exists`).

## What the games test

`Reproof/GameAttacks.lean` shows that the definitions count and show what they should.

- `wi_game_tight` carries Theorem 5(a) into Game WI. For the IOP that seals its witness in every leaf, some leaf hash meets the hypotheses of `wi_game_bound` and lets an adversary with $Q$ requests reach $\frac{1}{4}\sqrt{QN\delta}$, if $QN\delta\le 1$ and digests take at least 16 values. `chains_leak` is an instance of the clause on subtrees in 5(c).
- A good record holds the salt of every opened leaf, which gives that leaf's digest, and the record determines the last challenge (`record_verifies`). The prover gives up only if all its attempts fail (`first_none`). The shown data of Theorem 6 determine the root (`Forest.shown_root`, in `Reproof/TreeSaltLocality.lean`).
- Round-by-round errors bound the probability that an accepted transcript yields no witness (`rbr_sound`). The decoding of Proposition 4 undoes the compiler's encoding (`decode_encode`), and the verifier of Theorem 14(b) accepts honest transcripts (`sealed_acc_complete`).

`Reproof/BrokenVariants.lean` drops one hypothesis at a time, and gives an adversary that wins.

| Variant | Lean | Advantage |
|-|-|-|
| Plain salts, $T=0$ | `plain_salt_loses` | 1 |
| No shift, on leaves that are not uniform | `no_shift_loses` | At least $\frac{1}{2}-1/\lvert\mathbb{K}\rvert$ |
| (PWI) up to a small error | `echo_loses` | 1 |
| A pad under a plain salt, $T'=0$ | `plain_pad_loses` | 1 |
| Admission that does not test the claims | `lenient_check_loses` | $1-1/\lvert\mathbb{F}\rvert$ |
| Tapes that repeat for one value of $b$ only | `tape_rule_needed` | 1, less the probability of guessing the draws |

In the other direction, `oneSlot_complete` shows that Derive on the one-slot circuit gives an object that is again a valid child, for a compiler that never aborts and always outputs one fixed proof. `tape_rule_met` shows that $QR$ attempts on one constant tape obey the rule of Theorem 8(b). By `example_tape`, any adversary can be made to stop before it breaks that rule, which changes nothing while it obeys.
