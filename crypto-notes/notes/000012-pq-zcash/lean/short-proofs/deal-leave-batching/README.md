# Deal and leave: two generic steps

`ManySessionChainRule.lean` proves two generic steps behind [the page on proving a batch from shared witnesses](../../../notes/short-proofs/deal-leave-batching.md). Probabilities are finite sums with arbitrary real weights. The protocol, its hash and its other primitives are not modeled.

**From fixed challenges to adaptive ones** (Lemma 13, and its use in Theorem 3).

- `SessionHybrids.one` takes two responders whose messages depend only on their randomness and the challenges so far. Suppose that the empty sequence of challenges is valid, that every valid sequence extends to a full one, and that the responders' messages have the same distribution on every full sequence. Then a deterministic adaptive challenger, whose invalid challenges are ignored, sees the same distribution from both.
- `SessionHybrids.many` gives each of finitely many sessions its own pair of responders and its own independent randomness, under the same hypotheses. At each move the challenger sees the state of all the sessions, and names a session and a challenge. It again sees the same distribution from both sides.
- A one-bit example tests the definitions. One masked answer has the same distribution for both values of the secret (`masked_once`), and two answers under one mask do not (`masked_twice`). A challenger then reads the secret, whether it has two moves in one session (`masked_twice_run`) or two sessions share the mask (`shared_mask`).

**The interpolation step of correlated agreement** (under Lemma 5). The word "curve" in these names means a combination of words by the powers of a challenge $z$, up to some degree $\ell$.

- `VanishingCurves.vanishing_exists` holds over any field, with distinct evaluation points. If there are more monomials than constraints, with subtraction truncated at zero, then some nonzero trivariate polynomial $Q$ has $Q(X,z,P(X))=0$ whenever $P$ has degree at most $D$ and agrees with the combination at $z$ on at least $A$ points.
- `VanishingCurves.certificates` says that this counting condition, and the two side conditions of Lemma 5, hold for the ten certificates in Section H of the page. The kernel evaluates the sums. Two examples apply the theorem with the first certificate, and show that this certificate fails with one degree fewer in $z$.
