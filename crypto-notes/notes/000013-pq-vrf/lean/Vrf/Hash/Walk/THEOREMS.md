# Theorems of this folder

Design or topic: The secret walk (Theorem 6 of d-hash).

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`main`](Main.lean#L11) | [`Claim`](Statement.lean#L119) | For the secret walk with k tables of t secrets: honest proofs verify, a fork gives a named collision, the bounds on bias of the chain tree hold with c = (k + 3)/2^256, and against one key a classical attacker with q hashes and Q proofs has advantage at most q/2^128 + Pr[G_k(… G_1(q)) ≥ 1], which the three tail bounds and a kernel computation bring to 2q/2^128 at Q = 2^10 for 14 tables of 2^20 (9,184 B) and 35 tables of 2^14 (560 B); public indices fall to k proofs, and plain search with n trials, each of chance p, has advantage at least np/(1 + n(Q/t)^k) - n/2^256. | 615 |
| [`theorem6`](Main.lean#L7) | [`Theorem6`](Statement.lean#L69) | For one key and classical queries, at Q = 2^10 the advantage against pseudorandomness is at most 2q/2^128 for 14 tables of 2^20 and for 35 tables of 2^14, for every q. | 248 |
| [`at_bytes`](Main.lean#L15) |  | Theorem 6 holds for an oracle on byte strings, read at the bytes of the points. | 263 |
| [`controls`](Main.lean#L20) | [`Budgets`](Witness/Controls.lean#L27) | Outputs and challenges are free while hashes and proofs count, public indices lose the game of Theorem 6, plain search beats its bound at 35 tables of 2^14 with 2^11 proofs and at 12 tables of 2^20, both terms of the bound on secrecy are needed, weak hashes give forks and the named collisions, a verifier that skips the key is forked and steered, the collision terms are small, and the points have the listed bytes and blocks. | 514 |
| [`pin_G`](Witness/Process.lean#L9) |  | Values of G on small streams. | 6 |
| [`survives_one`](Witness/Process.lean#L13) |  | One query passes k tables with chance (1 - (1 - 1/t)^Q)^k. | 16 |
| [`pin_trials`](Witness/Process.lean#L16) |  | All m trials of chance Q/t succeed with chance (Q/t)^m. | 5 |
| [`few_tables`](Witness/Process.lean#L36) |  | The bound q/2^128 on the chance of passing all tables fails at 12 tables of 2^20 and at 31 tables of 2^14. | 16 |
| [`spelled`](Witness/Spelled.lean#L59) | [`Wired`](Witness/Spelled.lean#L9) | The scheme runs the algorithms, a proof opens its own input alone, the advantage is the gap in both directions, the claims of main hold as written out, with bias at 17/2^256 and 38/2^256 for the two shapes, and the hashed strings are prefix-free. | 618 |
