# Threshold walk signatures: Lean

Proofs for [One hash-based signature from a quorum of devices](../../../notes/signing/threshold-walk-signatures.md): the value of the cover term, the combinatorics of seeds and the algebra of the coin. The cover bound itself (Theorem 2 and Corollary 3) is in [`../walk-signatures`](../walk-signatures), as `Walk.cover_bound` and `Walk.cover_bound_instances`. The protocol and its security game are not modeled, and Theorem 4 joins these pieces on paper.

## The cover term (`CoverTerm.lean`, `Worn.lean`)

`Threshold.classProb` is the probability that q uniform paths meet every node of one class on a fixed path. The figures are at (L, h, w, g) = (96, 2, 6, 12), for any target path in each class. The kernel evaluates the two upper bounds in exact rationals.

- `Threshold.cover_term_triangle`: with three classes and q = 2^11, the sum over the classes, times 2^-12, is at most 2^-139.
- `Threshold.cover_term_square`: with two classes and q = 3·2^10, the sum over the classes, times 10·2^-12, is at most 2^-150.
- `Threshold.class_ge`: from below, the probability is at least 1 - k·(1 - 1/(M·4^w))^q, for M instances and a class of k layers.
- `Threshold.worn_out`: so at q = 2^20 all 94 instance nodes of a path are met, except with probability at most 94·2^-23.

## Who holds each seed (`QuorumHolderSets.lean`, Proposition 12)

A seed is named by the set of signers who hold it, and 1 <= t <= n.

- `Seeds.family_lower_bound`: take any family of holder sets. If every t-set meets all its members, and every (t-1)-set misses one, then it has at least C(n, t-1) members.
- `Seeds.honest_majority`: if also every member has a signer outside every (t-1)-set, then n >= 2t-1.
- The family of all sets of size n-t+1 meets these hypotheses. Every quorum of t signers meets each such set (`Seeds.quorum_holds_all`), every coalition of t-1 misses exactly one (`Seeds.misses_exactly_one`), and if n >= 2t-1 each has a member outside every such coalition (`Seeds.honest_holder`).

## The coin of Construction 1 (`QuorumHolderSets.lean`, Lemma 9)

These results hold over any finite field F, for polynomials f, b and e with d = δ+1 coefficients and Γ = b + Δ·f + e.

- `Coin.mac_correct`: Γ(z) - e(z) = b(z) + Δ·f(z), so an honest share passes the check (`Coin.check_honest`).
- `Coin.mac_forge_adaptive`: the forger knows f and e, sees Γ, and chooses each attempt (z, ρ, γ) from the outcomes of its earlier ones. One of V attempts passes with ρ ≠ f(z) on at most V·|F|^d of the |F|^(d+1) keys (Δ, b). For V <= |F|, guessing Δ meets this bound (`Coin.mac_forge_tight`).
- `Coin.share_unpredictable`: the predictor knows b and Δ, sees Γ, and obtains f(z) and e(z) at δ distinct points that it chooses adaptively. It guesses f at a further point on at most a fraction 1/|F| of the pairs (f, e). A repeated point returns the same values, so the points are taken to be distinct. In a field with enough points, some predictor is always right if e = 0 and Δ ≠ 0 (`Coin.share_without_mask`), or if it obtains δ+1 values (`Coin.share_past_cap`).
