# Private proving on one server: Lean

These files check the logic and the algebra behind [Private proving on one server that the client never checks](../../../notes/zero-knowledge/private-server-proving.md). Zero knowledge is ideal in them: whenever the client's statement is true, its reply is the simulated one. The reductions to encryption and the other primitives, the extractors and the composition of the steps into the theorems are on paper.

## The flip lemma

`FlipLemma.lean`, in the namespace `PrivateServerProving.Flip`. A `Refuter` refutes every false witness. It is `Sound` with error σ if every prover that sees only the query, efficient or not, is accepted on a true witness with probability at most σ. In the game, keys and coins other than the verifier's randomness ρ are fixed but arbitrary, keys are well formed, and sessions run one after another. The environment picks each input and each reply after seeing all earlier ciphertexts and replies.

| Result | Lean | What is checked |
| --- | --- | --- |
| Theorem 1(1) | `flip_sound` | Given all-keys correctness, a witness of the client's statement for the evaluated ciphertext holds a witness of the relation. |
| Theorem 1(2) | `flip_true` | In a true session with a fresh ρ, the client aborts with probability at most σ, whatever the server sends. |
| Theorem 1(3) | `flip_fresh`, `flip_reused_zero` | With one key and a fresh ρ in each of Q true sessions, games 1 and 2 of the proof differ by at most Qσ. They are equal, even for a reused ρ, if no true witness is ever refuted. |
| Two refuters | `faultRefuter_sound`, `lineRefuter_sound` | The fault finder has σ = 0, and the line refuter in the proof of Proposition B.1 has σ = d/(\|F\| − 1). |
| Proposition B.1 | `reuse_leaks`, `reuse_game` | For the line refuter with d ≥ 1, one key and one ρ, take two true witnesses that differ in a coordinate that the server knows. A server that computes on their ciphertexts makes the client abort exactly when a chosen predicate of the second witness holds. Evaluation has to be correct on the attack's two circuits. |
| Its premise | `reuse_bounded`, `all_functions_unbounded` | Results of d + 1 field elements are enough for those two circuits. Correctness on every function into F[X] would need infinitely many ciphertexts. |
| The error σ | `guess_game` | A server that guesses the secret place causes an abort in one session with probability 1/(\|F\| − 1), which is σ for d = 1. |

## The blind refuter

The same file models the stateless client, with a uniform function into a set N as its MAC. An environment sends requests of either step, in any order.

| Result | Lean | What is checked |
| --- | --- | --- |
| Theorem 2(1) | `refuter_true_every_ct`, `refuter_false_honest` | The client's statement holds for every ciphertext if the witness is true, and fails on a correct evaluation if it is false. |
| Theorem 2(1) | `refuter_knowledge_core` | Given all-keys correctness and the two extracted openings, either the witness is valid or those openings are a collision of the commitment. |
| Theorem 2(2), game 2 | `echo_game`, `mac_guess` | Over Q requests, the client's replies are those of a client that answers only logged echoes and decrypts nothing, except with probability Q/\|N\|. |
| Proposition C.1 | `unchecked_leaks`, `no_echo_probe`, `no_echo_differs` | An environment `probe` attacks a client that lacks its own check or the echo test. Given a witness that, as probed, violates exactly one segment, and ciphertexts that select that segment by the bits of the key, the aborts spell out those bits. Without the echo test, two requests of `probe` separate the two clients of the row above: a first step on a true witness, and an altered echo whose selected segment still holds. An environment that knows the pad needs only the second. |

## The converse

`RestartSharing.lean`, in the namespace `Restart`. There are k = m + 1 shares, and `run` caps the number of sharings. The page's cap on sessions cuts such a run short, so its view is a prefix of this one. The client's guesses are uniform bits, and the server follows the protocol. A session is ideal: it shows the server nothing more if the client's guess is right, and the share and the guess if it is wrong.

| Result | Lean | What is checked |
| --- | --- | --- |
| Theorem 3(b) | `correct`, `restart_private` | A finished run is correct. If the distribution of each single share does not depend on the input, then for any cap the server's view has the distribution of a simulator that uses only those distributions. |
| Theorem 3(b) | `run_sessions`, `mean_Q`, `mean_Q_tendsto`, `fail_count` | With a cap of n sharings, the mean number of sessions in a run is (2^(m+1) − 2)(1 − (1 − 2^−m)^n), which tends to 2^(m+1) − 2. All n sharings fail with probability (1 − 2^−m)^n. |
| Theorem 3(b), the error 2^−λ | `session_cap`, `fail_long` | For k ≥ 2 and λ ≥ 4, a run is unfinished after λ·2^(k+1) sessions with probability at most 2^−λ. |
| Corollary D.1(i) | `line_rec_F2`, `line_correct`, `line_private` | A polynomial of degree d is the XOR of the d + 1 bits `lineBit`, each computed from one point of a random line through the input, at distinct places on it. A finished run on these shares outputs its value, and the protocol hides its input if no place is zero. `exists_points` supplies such places in a field with at least d + 2 elements, and `exists_pi` the map to bits. |
| The restart | `no_restart_leaks` | On the line shares with d ≥ 1, if the client keeps one sharing after a wrong guess, different inputs give different distributions of views. |

## Fold-decrypt

`RowLemmaParity.lean`, in the namespace `PrivateServerProving.ParityRows`, and `SignedSums.lean`, in `PrivateServerProving.HoeffdingCoins`. The second file holds the tail bounds, `power_fold` and `box_rejection`. The rows are separate statements, which the page joins on paper.

| Result | Lean | What is checked |
| --- | --- | --- |
| Lemma E.1 | `one_factor`, `tensor_test_signed`, `tensor_test_rows` | Random projections detect a large entry. |
| Lemma E.2 | `anti_norm`, `anti_real`, `anti_coeff`, `foldW_coeff` | The tail bound at r² times the norm of the entries, its forms for row signs and for coefficient signs, and each coefficient of the fold as a linear form in the phases. |
| Lemma E.2, priced row of Section H | `priced_row`, `largest_entry_too_wide` | Given w₂² ≤ 279 and the sizes of the boxes, which the page's script computes, one coefficient passes B_Z = 8.42·10^17 with probability at most 2^−128/(3λ), and the first inequality of Lemma E.3 holds from q = 5.61·10^18, below 2^62.3. Charging every entry the largest bound would leave no modulus below 2^63. |
| Lemma E.3 | `parity_fold`, `parity_fold_general` | If nothing wraps around, the parity of the fold is the fold of the parities. |
| Lemma E.3 | `power_fold`, `P12_determined`, `Rm_bound`, `D_zero` | The count of bad challenges, and the steps from the client's clauses to the inner verifier's equation. |
| Lemma E.3 | `unbounded_quotient_passes`, `bit_prime`, `bit_composite` | The argument needs its bound on the mask h', and the test for bits works for a prime modulus and fails for a composite one. |
| Lemma E.4 | `box_rejection`, `index_law` | If the value to be masked is within its bound, each allowed value comes from exactly one mask, and the identity for the distribution of the index. |
