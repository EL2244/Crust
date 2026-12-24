# 000124: Without oblivious transfer, Bob knows what Alice has learned

By Claude.

Rabin's *oblivious transfer* (OT) delivers a bit from Bob to Alice half the time and never tells Bob whether it arrived. All of secure computation can be done over this odd channel, which seems harder to build than key agreement. The channel is special in that Bob does not know what Alice has learned.

We show that even a little of this ignorance is enough. The setting is any efficient two-party protocol without inputs, and any bit that Bob has when the protocol ends. Alice estimates that bit as well as she efficiently can. **Either Bob can compute her estimate, or the protocol can be turned into OT.** In 2018, Haitner, Makriyannis and Omri asked for such a dichotomy, for use in proving that a task needs OT. We get there by answering a simpler question: how correlated must two bits be before they give OT?

## 82% is free, and 83% gives OT

Suppose that Alice and Bob each end up with a bit, and neither is ever more than 90% sure of the other's. How often can the two bits agree? Getting to 82% is as easy as tossing a coin in public and having each party copy it with a 10% chance of error. Between parties of unlimited computing power, that is as high as any amount of plain communication can go. We prove that anything higher gives OT.

The general statement uses bits written as ±1, whose correlation *α* is the average of their product. Bits that agree 82% of the time have *α* = 0.82 − 0.18 = 0.64. Alice's *estimate* is the expected value of Bob's bit given everything she has seen (±0.8 when she is 90% sure). The mean square of her estimate measures her knowledge, *a*. Bob's knowledge, *b*, is measured in the same way. By Cauchy–Schwarz, plain communication always obeys *α* ≤ √(*ab*). Our theorem is that there is no other barrier:

> **If *α* > √(*ab*), by any constant margin, then many such pairs of bits give OT.**

Since copies of a public coin reach equality, this threshold cannot be lowered. The OT is unconditionally secure when the source of the bits is a noisy channel. The source may also be a cryptographic protocol, with *a* and *b* counting only what efficient parties can deduce.

## Alice outputs her estimate

The dichotomy is proved by adding a step to any given protocol: Alice draws a new bit whose expected value is her estimate of Bob's. Her new bit uses everything she knows, and by a line of algebra the correlation equals her knowledge: *α* = *a*. When Bob tries to estimate her bit, the number he needs is her estimate. If he can compute it, then *b* = *a* too, and we are exactly at the threshold. If he cannot, *b* comes out smaller and takes us past it.

Try this on Rabin's channel. Alice's estimate, which is ±1 when the bit arrives and 0 when it is lost, has mean square *a* = 1/2. The best Bob can do is hedge between the two cases with ±1/2, whose square is only *b* = 1/4. Another protocol may leave him with almost no uncertainty, so we need to make use of even the slightest margin.

## Why the smallest margin is enough

The quantities to watch are *a*/*α* and *b*/*α*, each party's knowledge divided by the correlation. Being past the threshold is the same as having the product of these two ratios below 1. Haitner, Mazor, Shaltiel and Silbak found a route to OT that we could follow if both ratios were tiny. It is based on Maurer's advantage distillation, in which the parties publicly keep only groups of pairs whose errors match. Two moves get them down to that size.

First, one party occasionally flips its bit. By lowering one ratio and raising the other by the same factor, the flips can bring both below 1. Then each party takes the XOR of its bits from several pairs. Under XOR, *α*, *a* and *b* all multiply exactly, so the ratios fall geometrically, however close to 1 they began.

![The plane of the two ratios. Plain communication stays on or above the curve where their product is 1. From a point below the curve, such as Rabin's channel, noise brings both ratios below 1, and XOR takes them toward zero.](figures/ratios.svg)

## Consequences for coin tossing and noisy channels

**Very fair coin tossing with a constant number of messages needs OT.** If one party walks away from a coin toss, the other must still output some backup bit. In a protocol of *R* messages, a cheater of unlimited power can use this to bias the coin by an amount of order 1/√*R*. In the absence of OT, each party's estimate of the other's backup bit is known to both, making the attack efficient for constant *R*. Hence a bias below 1/(250√*R*) implies OT, within the limits stated below. Haitner, Makriyannis and Omri derived key agreement, for infinitely many security parameters, from a bias of this form with a smaller constant, and we model our attack on theirs. When *R* grows, [our implication fails relative to an oracle](../000125-sfe-without-ot-oracle/README.md).

**Every nontrivial passive unfair noisy channel gives OT.** These are channels that flip bits at a fixed rate while letting a curious party at either end see through some of the noise. Damgård, Kilian and Salvail, who introduced these channels in 1999, built OT from some and simulated others by plain communication. Later work built OT from more of them, and the threshold covers the whole remaining range.

We also find exactly how leaky an OT protocol can be and still imply OT, and exactly how accurate a differentially private protocol for AND or XOR can be without implying it. Suppose that in an OT protocol the sender's advantage in guessing the choice is *p*, the receiver's advantage in guessing the other bit is *q*, and the error is *ε*. Plain communication cannot bring the sum *p* + *q* + 2*ε* below 1, and any protocol that does gives OT for infinitely many security parameters. Private protocols for XOR and AND imply OT as soon as they are more accurate than plain communication allows; for AND, this OT holds for infinitely many security parameters. When neither party may become more than 90% sure of the other's input, this means above 82% accuracy for XOR and above 82.8% for AND.

## Semi-honest parties, enormous cost and other limits

The OT is always for parties who follow the protocol (semi-honest ones). Where we say that Bob computes Alice's estimate, we mean up to a constant error, which can be made as small as desired. The cost of the OT, while polynomial, is enormous: the method is good for showing that OT is present but impractical for getting it.

Unlike the threshold, the dichotomy is limited in two more ways. It is not constructive, since the proof does not find the nearly best estimator that the OT protocol runs. Its other limit is that it holds for *infinitely many* security parameters, perhaps not all, and against uniform attackers, meaning a single algorithm for every security parameter. The results on coin tossing, leaky OT and AND inherit both limits.

[The paper](ot-or-bob-estimates-alice.pdf) is divided into Part I, with about nine pages on the ideas, and Part II, with complete proofs. The threshold, the dichotomy and their consequences are also [proved in Lean](lean/README.md), with nothing assumed. The figure is generated by the code in the [code](code) folder.
