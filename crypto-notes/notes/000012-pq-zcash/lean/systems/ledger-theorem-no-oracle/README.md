# A ledger theorem with no random oracle in any circuit

This library proves the extraction theorem of [the ledger theorem's page](../../../notes/systems/ledger-theorem-no-oracle.md), and much of what is built on it. It models interactive oracle proofs, Merkle paths under a fixed function, finite trees of runs with infinite tapes of independent replays, the extractor and the finders, the ledger game and the example ledger. The statements are gathered in `MainLines/Statements.lean`, which is the place to start, and in `MainLines/Joined.lean`, which has the real authority game and the concrete parameters. `Witness/Games.lean` writes out the supply and theft games.

## The model

Names follow the page. Dec is the decoder of Definition 1. Brk turns witnesses into a collision, and Short is the event whose collisions need no witness (Section 4). Approve and Reveal are the requests of the authority game (Section 5). The *supplement* is [the page of extensions](../../../notes/systems/ledger-theorem-extractor.md).

Algorithms are functions, and time is $T$ times a count of runs and decoder calls. The aggregate, its reader and the ledger game are interfaces with assumed properties. Column knowledge, the reader's error $\kappa$ and the work factors are hypotheses. As on the page, a work factor is a statement about the finder built from the adversary. It expresses hardness only if the selection of proofs, Dec, Brk, the simulator of (Z1) and its draw of answered challenges can be computed in the time counted, and Brk on rejected runs too. Without that reading, column knowledge is soundness, and (Z1) says that the verifier's view does not depend on the witness.

Amounts are unbounded natural numbers with an injective encoding. Signers draw fresh randomness, with a new nonce at each first-round try. A signer may refuse a challenge and try again, by a test on that challenge and the earlier ones (`no`), as in Section 3(e) of the supplement. The page's extension of Theorem 4 to signers that keep only a seed, and Section 3(f) of the supplement for a nonce that is one string with a counter, are argued on paper.

## Results proved in full

| On the page | In Lean | What it says |
|-|-|-|
| Lemma 1 | `exchange_form` | Reading a tape only while the main run is new takes few draws in expectation |
| Theorem 1 | `all_witnesses`, with `ext_is_final` and `filter_facts` | The extractor's failure probability, and the expected numbers of runs and decoder calls |
| Lemma 2 | `budget_form` | A weighted count of fork points is at most $Q$ times a maximum over kinds |
| Lemma 3 | `link_order`, with `tables_give_trees` | The links put each proof's queries in order, except with probability $Q2^{-\mu}$ |
| Lemma 4 | `work_factor_general`, `levels_give_work` | Strict-time bounds give a work factor, if every try takes at least one step. A level for the repeated finders gives the work factors that Theorem 2 assumes |
| Lemma 6 | `ledger_covers_claims` | If every accepted spend has a witness, and no two calls of the validator, the claims and the witnesses collide, the pool covers the claims |
| Lemma 7 | `simulation_full` | The error of simulation, from (Z1) on the challenges that the prover answers, from (Z2) for the distinguisher of the proof, and from (Z3) as a bound $\delta$ on the probability of each first digest. In place of $`n'_A\gamma_1`$ it has $n_Am\,\delta\,(w+n_Am)$, where a first-round try passes with probability at least $1/m$ and $w$ counts the other parties' queries |

## Results proved in part

| On the page | In Lean | Scope |
|-|-|-|
| Theorem 2 | `ledger_bound_form` | The bound, under the hypotheses in `Hyp`, with time as a count |
| Lemma 5 | `one_replay`, `ledger_bound_replaced` | The inequality, with every $K_i=1$ as on the page, and its use in Theorem 2; the finder's time is not modeled |
| Theorem 3 | `supply_bound` | The model holds the spend types alone, and Brk searches whole trees |
| Theorem 4 | `authority_real` | Theft in the real game, with honest provers and adaptive Reveal, from (Z1) to (Z3), the rate $1/m$ and the real game's $\kappa$. The query bound, the work factors and the terms $T/W'$ and $T/W'_1$ of Short are hypotheses on the simulated game |
| Theorem 4, joint bound | `authority_bound_joint` | The simulated game. It assumes that game's $\kappa$, the same two terms of Short, and that keys are read only for their digests and for Reveal |
| Lemma 8 | `rs_iop_instance`, `rsIopColumn_zk`, `rs_ck_plus` | Column knowledge with Dec by interpolation, uniformity of the verifier's view for exactly $t$ opened points, and the supplement's (CK+) for the unique rows that lead |
| Lemma 9 | `hidden_signer`, `hidden_signer_replaced` | The simulated game on finite tapes, with the work factor assumed in the limit of long tapes (`LimitWork`) |
| Proposition 1 | `path_max_first_term` | The marking game behind the first term. Runs follow paths of a tree. If for every marking at most $R$ runs use a new edge, and an edge is marked with probability at most $m$, then two edges of one site are shown with probability at most $Rm$ |
| Theorem 5 of [the supplement](../../../notes/systems/ledger-theorem-extractor.md) | `last_fork`, `last_fork_ledger` | Tapes of $n$ draws, with an added error $c/n$ for a constant $c$ of the main line; then the ledger bound |

## The bounds at the page's parameters

`supply_at_112`, `authority_112` and `hidden_112` evaluate Theorem 3, Theorem 4 and Lemma 9 at the level set for target 112 in Appendix C, with birthday-level work factors and the long aggregate's $\kappa$. The first bound is below $1/2$ at $T=2^{113}$ (`supply_at_112_level`). The other two are below $0.39$ at $T=2^{112}$ (`authority_112_level`), apart from the error of simulation. Its term for stops has $m=64$ if no first challenge is refused (`passes_112`), and is at most $T^22^{-259}$ if $w\le T$, $6{,}400\,n_A\le T$, and at most eight of the uniform 32-byte nonces share a first digest (`stops_112`, `fresh_of_fibres`).

`supply_instance` is a game that meets all the hypotheses of the first. Its hash is TurboSHAKE256 as [note 000014](../../../../000014-standards/) defines it. `Concrete/TurboShake.lean` proves a form on numbers equal to it, which the kernel runs on two vectors of RFC 9861 (`turboshake_vectors`). Digests, links and grinding have the lengths of that set, and the note tree has depth 32. The adversary grinds proofs for an issue of two notes and a payment that spends both, which are accepted with probability at least $1-2^{-60}$. It then tries a withdrawal with no witness, and creates value with probability at least $2^{-101}$, against a bound of $2^{-84}$ at $T=2^{34}$. It opens each digest in one way, so no finder succeeds. The aggregate is the list of bodies. The IOP opens a column that holds the whole witness, and skips its test with probability $2^{-100}$. [The flat ledger's library](../flat-ledger-theorems/) proves column knowledge for a succinct IOP (`payment_proof_ck`).

`product_instance` is about `rs512`, the IOP of Appendix A for two values $a$ and $b$ with $ab=u$ and $a=v$. Its field has $2^{512}$ elements, and at most 16 of its $2^{16}$ columns are opened. It has (CK), and (CK+) as `plus512`. Its three errors are at most $2^{-176}$, honest rows are always accepted, and the instance $(u,v)=(1,0)$ has no witness.

Five toy games, `toy1` to `toy5`, instantiate the games of Theorem 2, Theorem 3, Theorem 4 after simulation, Lemma 9 and Theorem 4 before simulation. In `toy1` a cheater wins with probability $5/16$, against a bound of $3/4+12/W$ for every $W>0$. The other four have one-bit hashes, and show that their events can occur, with no bound below 1. No game instantiates `authority_bound_joint`.

## Witnesses and broken variants

These are in `Witness`.

| File | Names | What it shows |
|-|-|-|
| `Games` | `sup_iff`, `spend_iff`, `accepts`, `note_hashes` | The event Sup, the spend relation and the validator's rules, written out |
| | `inflated` | With a constant hash, Sup occurs although the spend has a witness |
| | `real_eq`, `play_done`, `play_approve`, `play_refused`, `play_reveal`, `play_other` | The theft game: uniform keys, what each request returns and logs, and the event Thf |
| | `honest_answer`, `honest_try`, `shared_table` | The honest prover gets the key, grinds on the shared oracle, and shows all its leaves |
| `Terms` | `digest_terms_needed`, `collision_terms_needed` | A prover with no witness always wins if the digest or $h$ is constant, so Theorem 2 needs its terms in $W_i$ and in $`W^{*}`$ |
| `Blind` | `eps_needed` | The supply bound needs the IOP's errors |
| | `Witness.blind`, `blind_accepts` | With an unbounded Dec, a verifier that asks only whether a witness exists has column knowledge |
| | `accept_all`, `no_witness` | A verifier that accepts everything has column knowledge with errors below 1 only if every instance has a witness, which fails for spends |
| `BlindThief` | `steals`, `thief_rest`, `work_false` | With the blind verifier on TurboSHAKE256, four queries steal with probability at least $2^{-31}$. At $T=2^{34}$ every hypothesis of `authority_112` holds but the work factors |
| | `authority_met` | If the same adversary first reveals the key, all the hypotheses hold, with a bound of $2^{-80}$. It requests no approval, so $\zeta=0$ |
| `Leak` | `leak_fails` | In the fifth toy, a prover that opens its key has no simulator |
| `Refusal` | `refusal_met`, `not_all` | A prover opens its secret at one challenge and refuses that challenge. Its hash has one value, its first digest is the 32-byte nonce, and its cap is $2^{32}$ tries. Simulation errs by at most $2^{-35}$ against $2^{112}$ queries and $2^{112}/6{,}400$ approvals, and no simulator covers every challenge |
| `Marking` | `two_occurs` | Two edges of one site can be shown |
| `ShakeEdge` | `shake_edges` | TurboSHAKE256 agrees with [pycryptodome](../../../code/systems/ledger-theorem-no-oracle/shake_edges.py) on eight bytes of output, at twelve lengths around its block edges |
