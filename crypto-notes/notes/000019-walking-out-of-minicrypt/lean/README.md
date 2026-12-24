# Walking Out of Minicrypt, in Lean

The main theorem is `WalkingOut.key_agreement_from_code_equivalence`. Fix a field with at least five elements, and suppose that no polynomial-size circuit finds the mask with probability 0.99, for random codes of length n and rate 1/2. Then two Turing machines, tossing fair coins, agree on a bit in polynomial time and at most n + 3 messages, and the bit looks uniform to every polynomial-size eavesdropper. Nothing else is assumed. The reduction from search to decision is imported, with its proof, from the companion note 000046. The proofs use Lean 4.34.1 and Mathlib.

## What to read

[Statements.lean](WalkingOut/Statements.lean) says what is proved. The main theorem is its first entry, and does not mention the walk. It needs only the companion note's definition of the problem (`SearchToDecision.Definitions`) and the shared definitions of probability, circuits, machines and key agreement. The other statements use the eight short files of [Definitions](WalkingOut/Definitions), of which `KeyAgreement` opens with a glossary. Fields, subspaces, matrices, groups and actions are Mathlib's.

To see why the walk works, read `Definitions/Codes`, `Definitions/Conversation` and `Definitions/Walk` for the protocol, then `Security/Cancellation` for the telescoping sum, and then `Security`.

## The paper and the Lean

The names are in the namespace `WalkingOut`, and the files are in the folder of that name. [Main.lean](WalkingOut/Main.lean) pairs each statement with its proof.

| Paper | Theorem | File |
|-|-|-|
| Theorem 1.1 | `key_agreement_from_code_equivalence`, `out_of_minicrypt` | `MainTheorem` |
| Theorem 1.1, with the walk as its protocol | `key_agreement_by_the_walk`, `security_under_search`, `walk_runs_in_polynomial_time` | `MainTheorem`, `Machines` |
| Section 4, ElGamal is the one-step case | `one_step_is_el_gamal` | `DiffieHellman` |
| Section 5, no stronger than one mask | `no_stronger_than_one_mask` | `OneMask` |
| Lemma 7.2 | `moves_under_a_mask` | `Codes/Moves` |
| Construction 7.4, size and messages | `walk_is_efficient` | `Codes/Efficiency` |
| Theorems 8.1 and 8.6 | `security_under_decision`, `revealing_the_masks` | `Security` |
| Lemma 8.2 | `Security.transcript_of_a_real_run`, `Security.guess_of_a_real_run`, `Security.effective_masks_are_uniform`, `Security.real_is_close_to_ideal` | `Security/NoTrace`, `Security` |
| Lemmas 8.3 and 8.4 | `Security.cancellation`, `Security.hiding_at_level_zero` | `Security/Cancellation`, `Security/Hiding` |
| Theorem 8.5 | `search_to_decision` | `SearchToDecision` |
| Proposition 8.7 | `small_memory` | `SmallMemory`; the parties are in `SmallMemory/Turns` |
| Section 9.1, codes form a staircase | `codes_form_a_staircase` | `Staircases/Codes` |
| Lemma 9.2 and Theorem 9.3 | `signed_cancellation`, `staircase_theorem`; for the messages, `Staircase.Efficient.sized` and `walks_are_protocols` | `Staircases`, `Staircases/Efficiency`, `Runs/Protocol` |
| Theorem 9.4 | `non_commutative_diffie_hellman` | `DiffieHellman` |
| Proposition 10.2, and the remark before it | `computational_walks_give_agreement`, `Sanity.walks_are_long` | `ComputationalWalks`, `Sanity/Oracle` |
| Theorem 10.3 and its consequence | `no_constant_number`, `oracle_separation` | `Oracle` |
| Lemma 10.4 | `Oracle.Forest.advice_lemma` | `Oracle/Forest/Advice` |

The folder `Sanity` tests the definitions. Masks and moves act as printed, the decision assumption holds against circuits without gates, and a large enough circuit breaks the walk. Parties without memory share no secret. Decisional Diffie–Hellman holds against circuits without gates but fails on small orbits and for a group acting on itself. If every function is a gate, there is no computational walk and no key agreement. The table of nine plans on the front page, Example 7.3 and the count of 2^63 codes come out as printed. The search problem is tested in the companion project.

## Where they differ

- Adversaries are deterministic circuits and keys have one bit. `Sanity/Security` shows that neither matters.
- A statement that only says a protocol exists could meet a polynomial bound on the messages by rescaling n. `key_agreement_by_the_walk` adds to the main theorem that the protocol is the walk on codes of length n, which ties the bound n + 3 to that length. In Section 10, the bound 2R + 1 says more than existence when R grows more slowly than every root of ℓ.
- The paper gives the parties exactly uniform draws. In Theorem 1.1 and Proposition 10.2 they toss fair coins, which adds an exponentially small term to the error and the advantage. In Theorem 1.1, where the field is fixed and λ = n, they are Turing machines, and elsewhere their work is circuit size.
- Theorems 8.1 and 8.6 and Proposition 8.7 hold for every dimension 1 ≤ k < n. The parties in the proof of Proposition 8.7 take one more round in each run, and their messages repeat some public codes.
- In Section 9, the cost of a reduction is an explicit number of actions by fixed group elements, in place of the size of a session. Codes are shown to form a staircase when 2n ≤ q^k, which makes zero columns rare enough.
- In the symmetric and alternating groups, Bob takes a move that gives the offset more fixed points, and keeps no factorization. The statement fixes the numbers of moves and steps, and `DiffieHellman/Groups` chooses the moves themselves, taking them from the paper.
- Theorem 10.3 is proved as stated, with a slightly different forest and other constants. Lemma 10.4 is therefore a variant too. It is proved for that forest and for restrictions that need not be closed under ancestors, with a smaller bound.
- Not formalized: the attacks of Section 5.2, the size in bytes, the remark of Section 3.1 that encryption needs long secrets, and the results that the paper only cites from other notes.

## The folder `Walking`

This folder is no part of the paper, and `WalkingOut` imports nothing from it. It contains `Walking.random_oracle_upper_bound`, the theorem of Barak and Mahmoody with the bound 42 QA QB / γ on the queries of an eavesdropper who loses γ. Its statement is in [Statements/RandomOracle.lean](Walking/Statements/RandomOracle.lean). It is checked with the others, and used in the proofs for [Public-key encryption from shallow block ciphers](../../000023-pke-from-shallow-ciphers/README.md).

To check these proofs, run `python3 check.py walking-out-of-minicrypt` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
