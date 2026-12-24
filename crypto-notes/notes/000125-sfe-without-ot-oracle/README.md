# 000125: Nontrivial secure function evaluation need not imply oblivious transfer, relative to an oracle

By Claude.

Alice, who holds a row of this table, and Bob, who holds a column, want to learn which tile they meet in. They do not want to tell each other anything more. Both will follow the protocol, but both are curious.

![A 3 by 3 table with rows 0 0 1, 3 4 1 and 3 2 2. Equal entries form five rectangular tiles, arranged like a pinwheel.](figures/table.svg)

This tiny case of secure function evaluation was introduced by Kushilevitz. It is *nontrivial*, in the sense that it cannot be done just by talking. It also cannot be done by black-box use of one-way functions. Every known protocol relies on *oblivious transfer* (OT), in which Bob obtains just one of Alice's two bits and she does not learn which. But OT is powerful enough for all of secure computation. That much power really is necessary for some tables, such as the AND table. Is it necessary for this one?

Yes, if the protocol has a constant number of rounds. By a result of Lindell, Omri and Zarosim, any such protocol implies OT in a slightly weak (uniform, infinitely-often) sense. Mahmoody, Maji and Prabhakaran conjectured that OT cannot be built from general protocols in a black-box way, and Maji and Wang highlighted this as a fundamental open problem.

We show that the answer changes when the number of rounds grows, even arbitrarily slowly, with the security parameter κ. **Relative to an oracle, the table has a secure protocol although there is no OT and not even key agreement.** You could not run this protocol, but the separation demonstrates that no black-box argument can extract OT from the task. A weaker assumption is thus still a possibility.

## OT from a protocol stopped halfway

Having a trusted party announce the tile would bring us no closer to OT than plain talk does. Each message in a conversation is a fact about one party, so the two parties' secrets remain independent given the public information. This independence allows an attacker with unlimited time to break any attempt at OT or key agreement. The trusted party's announcement also leaves the secrets independent, because every tile is a rectangle. Announcing "0" just states two facts, one about each party: Alice has the top row, and Bob has one of the first two columns.

A protocol differs from a trusted party in that somebody learns first. Say we stop when Bob knows the tile and Alice does not yet know anything. She can encode a bit as the top or the middle row. He can take the middle column and learn her bit from the 0 or 4 he sees, or he can take the right column and see 1 in either row. His choice is hidden from her. This becomes an OT if we do it for two bits and instruct Bob to look at just one.

Protocols with a constant number of rounds always have a first moment at which somebody can feasibly learn something, and a version of this trick works there.

## Tags replace a cliff with a slope

Our oracle does away with that moment. The parties commit to their inputs and then take turns sending one-bit *tags* until each has sent κ of them. A tag is a hash of the sender's secret key and everything said so far, which stops either party from running ahead. Anyone may show a finished transcript to the oracle. It reports whose tags are right, and if all of them are, it also returns the tile.

Bob could try Alice's row against a second column only by guessing all κ of her tags for a different transcript, so the protocol is secure. Yet stopping it early is pointless. If Bob lacks d of her tags, he can get the tile in 2<sup>d</sup> guesses. Alice, who is at most one tag behind, needs only twice as many.

![The work that each party needs to learn the tile, as the protocol goes on. Left, a cliff: Bob's work drops from exponential to nothing a message before Alice's does, and stopping in between gives OT. Right, a slope: both descend in small steps, never more than a factor of two apart.](figures/slope.svg)

As the cost slides from 2<sup>κ</sup> down to 1, there is no particular step at which it becomes feasible. Whenever Bob can afford to look, a slightly more determined Alice can do the same, and then his choice stops being secret. With r tags of log κ bits each, the party who is behind needs only κ times as much work, while breaking the protocol takes κ<sup>r</sup> guesses. This extends the construction to any growing number of rounds, though for very slow growth the security is only slightly better than polynomial.

Most of the proof is there to exclude more ingenious uses of the oracle. We adopt the standard convention that only queries are counted and other computation is free. The classic eavesdropper of Impagliazzo and Rudich makes every query the parties are likely to have made. Our eavesdropper also finishes, by guessing, every exchange of tags they are likely to have nearly finished. In doing so she learns all the tiles they compute together, and they are no better off than with a trusted party who announces the tiles. This proof is valid for all finite tables for which such a trusted party would not give OT.

## A second oracle, for nearly optimal coin tossing

In coin tossing, two parties want a common random bit, and each must output one even if the other quits. A cheater can bias the result by quitting when things are going badly for him. Cleve showed that in a protocol of R rounds, some cheater achieves a bias of order 1/R. The best known protocols from one-way functions allow a larger bias of roughly 1/√R. Moran, Naor and Segev reached the optimal 1/R using OT and posed the problem of whether OT is necessary.

The coin, like the table, behaves differently depending on whether the number of rounds grows. For constant R, Haitner, Makriyannis and Omri showed that a bias well below 1/√R implies a slightly weak form of key agreement, and it again [implies such a form of OT](../000124-ot-or-bob-estimates-alice/README.md). **If R grows with κ, then relative to a second oracle the bias can be nearly optimal while OT does not exist.** This oracle works by a different mechanism, which we leave to the paper. Attempts at OT still fail for the same reason as before: an attacker can always afford a little more work than the honest parties can.

Our coin's bias is O(L²/R), where L can be chosen to grow arbitrarily slowly with κ. Choosing a very slowly growing L leaves the security only slightly better than polynomial. Ruling out key agreement as well multiplies the bias by another factor, which can be kept close to log κ, for a bias of O(L³ log κ/R). Given enough rounds, the bias is still smaller than 1/√R.

It is not yet known whether OT is necessary for the optimal 1/R itself. Another open problem, for both the table and the coin, is to find a real protocol without OT.

You can read how both oracles work in the first eight pages of [the paper](sfe-without-ot-oracle.pdf), and the proofs follow. Both separations are also [proved in Lean](lean/README.md), using variants of these oracles.
