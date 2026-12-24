# A cheap private protocol would compress its function, in Lean

All five lower bounds of the paper are proved, with its constants and with no assumptions: for almost all functions, 2n OTs, k(k−1)n/2 triples, 7n bits among three parties, 4n bits in two simultaneous messages and k²n/3 bits in k of them. So are the upper bounds for weak privacy and, for two messages, the sharpness of the condition 2δ + ε < 1 on the correctness and privacy errors. In each model we also construct a protocol for every function, so no bound holds for want of protocols. The project uses Lean 4.34.1 and Mathlib.

**To trust it,** read [Definitions](CostOfPrivacy/Definitions.lean) (320 lines) and [Statements](CostOfPrivacy/Statements.lean) (160 lines). Besides Mathlib, they use only the shared library's finite distributions, statistical distance and entropy (`Shared.Probability.Definitions` and `Shared.Probability.Entropy.Definitions`). An interactive protocol is given by its next-message functions and is run round by round; the rectangle property is proved from that. As in the paper, the parties follow their instructions, their randomness has finite support, the number of rounds is bounded, and the bits among three parties are those of prefix-free messages.

| Paper | Statement | Proof |
|-|-|-|
| Theorem 7.1, Corollary 7.2 | `TwoPartyBound`, `OTBound`, `OTCallsBound` | TwoParties, Main |
| Theorem 8.1, Corollary 8.3 | `ManyPartyBound`, `TripleBound`, `TripleLeadingTerm` | ManyParties |
| Theorem 9.2, Corollary 9.6(a), (c) | `ThreePartyEntropy`, `ThreePartyBits`, `TailoredCorrelationBound` | ThreeParties |
| Theorem 10.2, and so Corollary 9.6(b) | `TwoMessageBound` | TwoMessages |
| The remark after Theorem 10.2 | `TwoMessageThreshold` | Protocols/Threshold |
| Theorem 11.2, Proposition 11.4 | `ManyMessageBound`, `ManyMessageTotal`, `OneBitInputsBound`, `PerfectIsWeaklyPrivate` | ManyMessages |
| Proposition 12.1, Remark 12.2 | `WeakPrivacyManyParties`, `WeakPrivacyTwoParties` | Protocols/WeakPrivacy |
| Example 6.7(a), (b) | `MaxInfoCounts`, `RandomOTsImplementCalls` | Sampling/MaxInfo, Protocols/RandomOTs |
| Every function has a protocol; the inner product needs only n OTs, and a circuit one triple for each AND gate | the four statements that end in `Suffice`; `InnerProductProtocol`, `OneTriplePerAnd` | Protocols |

The theorem that proves `OTBound` is `ot_bound`, and so on. [Sanity](CostOfPrivacy/Sanity.lean) tests the definitions on small cases. The AND of two bits costs one OT in each form of output, or one triple. Three parties compute XOR with three bits. Protocols that give the inputs away, or that signal by silence, are refused. The file also restates "almost all" in terms of counting.

**To see the idea,** start with Counting/Compression, where every bound ends (`Worth.incompressible`, Lemma 5.1). Then read Sampling/Lists and TwoParties. The other named steps are `Protocol.rectangle` (Lemma 6.4, from the cut-and-paste lemma `Protocol.view_paste`), `Protocol.exists_samples` (Lemma 6.9), `covering` (Lemma 6.11), `ThreeParties.triangles_are_scarce` (Proposition 9.4) and `ManyMessages.flips` (Lemma 11.3). The last two assume only the properties of a protocol that their proofs use; `triangles_are_scarce_of_protocol` and `flips_of_private` state them for protocols.

## Where Lean and the paper differ

Some statements say a little more.
- Theorem 7.1 and Corollary 7.2 cover the three forms of output at once, and the fraction in Theorem 7.1 is explicit.
- The OT bound is also proved for adaptive calls to an ideal OT, in the same three forms. The conversion to random OTs is cited in the paper and proved here.
- Corollary 9.6(c) bounds the entropy of the correlation, and with it the length of its strings.
- With k parties, simultaneous messages may come from any finite sets.

The lemmas take the forms that their uses need, and each file's opening comment says how. Descriptions are not written out as bit strings: their lengths satisfy Kraft's inequality. The corollaries on OTs and triples take a union bound over the number used. Lemma 11.3 loses one bit per message to rounding, which does not affect the results.

Not formalized, and not used: the reductions between forms of output in Remark 6.3, the 1-out-of-q and string OTs of Example 6.7(c) and Remark 7.3, the fact that a call to OT gives a random OT, the remark on an offline part after Lemma 11.3, and the earlier bounds that the paper cites.

To check these proofs, run `python3 check.py private-computation-lower-bounds` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
