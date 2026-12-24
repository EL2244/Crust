# Lean for the short batch proof

`LoopCounting.lean` proves the two counts in Lemma 7 of [the short batch proof](../../../notes/short-proofs/short-batch-proof.md). It models a sampling loop as a process with finitely many answers, a stopping rule and a distribution of answers that may depend on the state. Oracles, reductions and running times are not modeled. `P.pr E N s` is the probability that the state after $N$ draws, or at an earlier stop, satisfies `E`. For independent answers, `val_iid` shows that this is the product distribution on sequences. The names are in the namespace `SamplingProcesses`.

| Theorem | What it says |
|-|-|
| `progress_wide` | If the values outside the $K$ likeliest have probability at least 1/8, then $16(K+1)$ samples show $K+1$ distinct values with probability at least 1/2. `progress_wide_adaptive` is the form for a general process |
| `progress_long_loop` | If each sample stops the loop or adds an entry with probability at least 3/8, entries are never removed, and a running loop has at most $A$ of them, then it survives $M=6(A+1)$ samples with probability at most $e^{-M/12}$ |
| `uniform_wide`, `counter_progress` | The hypotheses can be met for every $K$ and every $A$: by the uniform distribution on $2K+2$ values, and by a counter that grows at the given rate |
| `collect_narrow`, `counter_stuck` | Without them the bounds fail: $K$ values never show $K+1$, and a counter that never grows survives with probability 1 |

Lemma 3 and its value at the page's parameters are in [the development for hidden hash calls](../hidden-hash-call-proof/), and the identity of Lemma 2 is in [that for the batching page](../../recursion/cross-prover-batching/).
