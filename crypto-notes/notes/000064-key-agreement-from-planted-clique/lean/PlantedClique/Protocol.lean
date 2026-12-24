import PlantedClique.Protocol.Correctness

/-!
# The protocol (Section 9)

One run ends with a sign `a` for Alice and a sign `b` for Bob. Each party draws a signal, and Bob also draws a sign for
each edge. On each edge they hold a conversation, which leaves Alice with a sign whose mean is nearly proportional to
Bob's sign times the inner product of the two signals. The product of these inner products over the edges is positive
on average. So if each party multiplies its signs, the results are correlated, although neither has counted anything.
Bob's filter weakens this correlation, and is there only for the sake of security.

| File | Paper | What happens there |
|-|-|-|
| `Edge`, `Run` | Construction 9.3 | The conversation on one edge, and the whole run. |
| `Estimates` | Section 13 | The lemmas on random signs, at the parameters of the protocol. |
| `Reflection`, `Reversal` | Lemma 9.4 | A round can be sampled backwards, and its message is nearly uniform. |
| `Blind` | Lemma 9.5 | Bob might as well reply before Alice has drawn her secrets. |
| `Correctness` | Proposition 9.6 | A real run has E[a b] ≥ m^(-1/4). |

The proof of security uses Lemmas 9.4 and 9.5 again. Bob's filter (Section 9.1) and the way in which the parties take
turns are shared with Part III, and are in `Filter.lean` and `Turns.lean`.
-/
