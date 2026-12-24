# Soundness of Kilian's protocol and interactive BCS from one rerun

These files check the theorem of [the page of the same name](../../../notes/short-proofs/kilian-bcs-soundness.md). A classical prover commits to proof strings, receives challenges and opens some positions. All distributions are finite, and the commitment is an abstract predicate that checks openings.

Running time is not modeled. In place of a binding error, the bounds use the *conflict probability*: the probability that a run and a rerun on fresh challenges give valid openings that disagree at some position. The soundness bounds take the statistical soundness of the PCP or IOP as a hypothesis. All names are in the namespace `ForkRerunSoundness`.

## The theorem

| Name | File | What it proves |
|-|-|-|
| `plur` | `KilianSoundness.lean` | There is a table from which a run deviates with probability at most the square root of the length times the conflict probability. This is the core of Lemma 2. |
| `kilian` | `KilianSoundness.lean` | In Kilian's protocol, a false statement is accepted with probability at most the PCP's soundness error plus that square root. |
| `ibcs` | `InteractiveBCS.lean` | The same holds for interactive BCS, with one square root for each round, whose rerun starts from that round. Each commitment may depend only on earlier challenges. |
| `ibcsRobust` | `InteractiveBCS.lean` | For non-adaptive verifiers the rerun can be aimed by rejection at a position that the first run opened (the page's section on related work). The bound improves if the IOP stays sound when a few answers are changed. |

## Witnesses

`Witnesses.lean` tests the definitions. With a perfectly binding commitment, `kilian` gives exactly the PCP's error (`binding_gives_eps`). The bound is false without the length under the root (`no_length_false`) and without the root (`no_root_false`), and `ibcs` is false if a commitment may depend on its own round's challenge (`no_causal_false`).
