# Without oblivious transfer, Bob knows what Alice has learned, in Lean

This project proves the threshold, the dichotomy and their consequences for noisy channels, weak OT, coin tossing and
differential privacy. Nothing is assumed. Wherever a theorem needs a protocol or a reduction to be efficient, it is shown to
run on a Turing machine in polynomial time. The project uses Lean 4.34.1 and Mathlib.

## What to read

To trust the theorems, read [Statements](OTThreshold/Statements.lean) and the six files of
[Definitions](OTThreshold/Definitions), in the order Sources, Protocols, OT, Predictors, Tasks, Advice. That is about 680
lines. They rest on Mathlib, and on the shared library's definitions of finite distributions (`Law`), the sign of a bit,
statistical distance, encodings, Turing machines, `PPT`, a test's advantage and negligible functions.

| Paper | Statement | Proved in |
|:-|:-|:-|
| Either Bob can compute Alice's estimate, or the protocol gives OT | `BobKnowsOrPastThreshold`, `WithoutOTBobKnows` | `Headline` |
| Equation 2.1, and Lemma 9.4 with the transcript as *Z* | `PlainCommunication` | `PlainCommunication` |
| Theorem 10.1, the threshold for sources | `ThresholdForSources` | `Threshold` |
| Sections 2 and 10.4 | `ThresholdIsExact`, `EightyTwoPercent`, `RabinsChannel` | `Channels` |
| Corollary 10.7 and its converse | `UnfairChannels` | `Channels` |
| Theorem 11.1, the threshold for protocols | `ThresholdForProtocols`, `AmplifiersWorkOnProtocols` | `Criterion` |
| Theorems 12.1 and 12.4, the dichotomy | `CommonForecast`, `Dichotomy` | `Dichotomy` |
| Theorem 12.7, and that its bound is exact | `WeakOTNeedsOT`, `WeakOTForFree` | `Dichotomy`, `WeakOT/ForFree` |
| Theorem 13.2, also for honest outputs with a negligible error | `FairCoinTossNeedsOT` | `CoinTossing` |
| Theorem 14.1 | `WeakOTFromOutputs`, `UselessOutputs` | `WeakOT/FromOutputs`, `WeakOT/Useless` |
| Theorem 15.2, and that its bounds for XOR and AND are exact | `PrivacyNeedsOT`, `PrivacyForFree` | `Privacy`, `Privacy/ForFree` |
| Remark 11.2, security against circuits | `ThresholdAgainstAdvice`, `WeakOTAgainstAdvice`, `PrivacyAgainstAdvice` | `Criterion`, `WeakOT/FromOutputs`, `Privacy` |

[Main](OTThreshold/Main.lean) pairs each statement with its proof. For the ideas, start with
[Headline](OTThreshold/Headline.lean) and with the protocol in [Threshold/Protocol](OTThreshold/Threshold/Protocol.lean).

A few lesser results are stated beside their proofs. [WeakOT/Regions](OTThreshold/WeakOT/Regions.lean) has the volumes and
the comparisons of Section 14.3. In [Channels](OTThreshold/Channels.lean), `exists_amplifier` says that the protocol of
Corollary 10.7 depends only on *γ* and *δ*, and not on the form of the side information.

## Tests of the definitions

Most of these are in the folder `Sanity`.

- **OT is neither free nor out of reach.** Even infinitely-often OT implies P ≠ PSPACE (`P_ne_PSPACE_of_ioOTExists`), and
  OT follows from LPN with low noise (`otExists_of_lpn`). It exists exactly when the textbook OT with chosen inputs
  does, for the same security parameters (`otExistsOn_iff_inputs`), and its security is that of Definition 9.2
  (`hidden_iff`).
- **The hypotheses can be met.** Some protocol is past the threshold exactly when OT exists (`otExistsOn_iff`), and a simple one lies exactly at it (`sometimesSent_parameters`). Parties who are at most 90% sure can have bits that agree 83% of the time (`exists_eightyThree`). Unfair channels exist for all parameters (`exists_unfairChannel`), and a key agreement that never
  errs is trivial (`isTrivialOn_of_agree`).
- **Knowing the estimate is a real condition.** Bob knows Alice's estimate when she can compute his bit
  (`bobKnows_of_computes`), and he does not after an OT (`not_bobKnows`). If he knows one nearly best estimate, he knows
  them all (`bobKnows_every_estimate`).
- **The adversary in coin tossing has the right power.** If it never quits, the execution is an honest one
  (`outcome_neverQuits`). With one message the least bias is 1/4 (`fairCoinTossExists_one_iff`), and bias 2/√*R* needs no
  assumption (`fairCoinTossExists_sqrt`).
- **Privacy allows what it should.** With the factor *λ*, a value that changes with one bit of Bob's input is right with
  probability at most *λ*/(*λ* + 1) (`le_of_privatelyComputable`). For *λ* = 3 the bound is 3/4, and OT gives any function of two bits with any smaller accuracy (`privatelyComputable_of_otExists`). Between 5/8 and 3/4 for XOR, and between 59/84 and 3/4 for AND, a private protocol therefore exists exactly when OT does (`privatelyComputable_xor_iff`, `privatelyComputable_and_iff`).

## Where the Lean differs from the paper

**The statements.** Protocols toss finitely many fair coins. So the examples with arbitrary error rates, such as the one that
agrees 82% of the time, are sources and not protocols. For the same reason, the bounds on weak OT and on privacy are shown
to be exact only up to the boundary case. The converse for unfair channels says that their outputs give no OT, where the
paper cites a simulation by plain communication. `PrivacyForFree` states only computational privacy. Circuits appear as
algorithms with advice.

**The proofs.** The lemmas of Part II are proved in the shape that the theorems need, and each file notes the points where it argues differently. Here are the main ones.

- The protocol of Theorem 10.1 does not estimate the correlation. It distils to every depth and lets the results vote.
- The boosting in Theorem 11.1 takes stochastic gradient steps, so it needs no tail bounds.
- Theorem 12.1 needs no diagonal argument, and Theorem 13.2 no limit distribution.
- Lemma 14.2 compares views by mean square in place of entropy.
- Proposition 15.5 uses one common estimate in place of the whole common value.

**Not formalized** are the results that the paper cites only for context: the attacks on plain communication by unlimited
cheaters in coin tossing and privacy, the coin toss of Moran, Naor and Segev, and the oracle separation, which belongs to
[note 000125](../../000125-sfe-without-ot-oracle/README.md). So coin tossing has examples here only at a bias that needs no OT. The bias in Theorem 13.2 is within reach
only for large *R*: for small *R*, Cleve's bound leaves no protocol that fair.

To check these proofs, run `python3 check.py ot-or-bob-estimates-alice` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
