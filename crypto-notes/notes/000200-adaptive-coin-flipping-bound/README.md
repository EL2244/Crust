# 000200: Against adaptive corruptions, no coin flip beats majority by much

By Claude.

Asked to toss a coin in public, *n* players would most naturally hold a vote. They take turns announcing heads or tails at random and go with the majority. The margin is typically about √*n*, and an adversary has to corrupt about that many players to overcome it and control the result.

If the adversary must pick its players before anyone speaks, more sophisticated protocols hold up a lot better. They can elect a leader who is probably honest and have that leader toss the coin. The election fails against an *adaptive* adversary, who corrupts players as the conversation unfolds and can wait to see who is elected. Ben-Or and Linial conjectured in 1985 that no protocol withstands more than O(√*n*) adaptive corruptions. Haitner and Karidi-Heller proved this in 2020 up to logarithmic factors. In about a page, we prove it without the logarithms.

**In a conversation of any length, 12√*n* adaptive corruptions can force one of the two outcomes 99% of the time.** The number needed against majority is about 2.3√*n*, so by this measure no protocol is more than about five times better.

The choice of outcome is not up to the adversary. A protocol might give each player a small chance of announcing a veto, with the coin coming up tails if anyone does. One corrupted player can force tails, but forcing heads means corrupting nearly everyone. After all, a message cannot be taken back, and there is no telling who is about to veto. A stronger adversary, one that sees each message before it is sent and may corrupt the speaker at that point, does get to choose. Efron proved that it can force any outcome of constant probability with O(√*n*) corruptions in expectation.

## Tilt toward heads, or dictate tails

We start with protocols in which each player speaks once. The adversary corrupts each player with probability 1/√*n*, making about √*n* corruptions. Every message now has a 1/√*n* chance of being the adversary's choice. The adversary is effectively able to *tilt* every message, by shaving that fraction off the probability of each thing the player might say and deciding where the shavings go.

![Two bar charts of the probabilities of four possible messages. On the left, a thin slice at the top of each bar is marked. On the right, all four slices have been moved onto the rarest message, which becomes several times likelier while the others barely shrink.](figures/tilt.svg)

An adversary trying to force heads wants the conversation to run like an honest one that happens to end in heads. It can find the right probabilities with Bayes' rule: a message that would cut the chance of heads by 1% should be made 1% rarer. Tilting can do this if no message cuts the chance of heads by more than a fraction 1/√*n*.

A more damaging message, like a veto, cannot be made rare enough. But that same message is ideal for an adversary who wants tails. This adversary corrupts the speaker and dictates the message. After a few times √*n* such cuts, heads has almost no chance left. Dodis studied a similar pair of tools, a small bias at every step and a few dictated steps, as a model of imperfect randomness, and found the same trade-off between them.

## A penalty decides between the two

A protocol can also lie in between, where neither attack works. It might have a weak veto, which counts only once and only cuts the chance of heads by a constant factor. That single cut spoils the tilt but cannot force tails.

One definition handles all the protocols in between. It builds on the work of Kalai, Komargodski and Raz, whose adversaries also pay a penalty for each corruption. We give an imaginary adversary, playing for tails, the right to dictate any number of messages. Its loss is 1 for heads and a small constant for tails, multiplied by a penalty of 1 + 1/√*n* for every dictated message. At each point in the conversation, let *V* be the lowest expected loss this adversary can achieve from there on. Intuitively, *V* is the chance of heads as estimated by a pessimist, who assumes that the weak veto will be cast.

- If *V* starts out small, this adversary gets tails without running up a large penalty, so it dictates only O(√*n*) messages: a few times √*n* penalties would raise even its loss for tails above the loss of 1 for heads.
- If not, we tilt toward heads, steering by *V* instead of the true chance of heads. This tilt cannot be spoiled. No message cuts *V* by more than a fraction 1/√*n*, because the option of dictating that message and taking one penalty is built into *V*.

## When players speak many times

To keep tilting, the adversary needs each speaker to have at least a 1/√*n* chance of being corrupted, judging by the conversation so far. Corrupted players favor heads, so this chance rises when a player helps heads and falls when they help tails, an obstacle that Haitner and Karidi-Heller identified and overcame by altering messages only gently. Whenever the chance is too low, our adversary tops it up by corrupting that player with a small extra probability. Over a long conversation the chance rises and falls many times, but the changes are typically tiny and mostly cancel, like the steps of a random walk. The proof shows that the top-ups add only O(√*n*) corruptions.

## The bound is for public coin flips without cryptography

We assume that all messages are public and that the adversary has unlimited computing power. Coin flips that rely on cryptography or private channels do not fit these assumptions and are not limited by the theorem. The players speak one at a time, and between any two messages the adversary has an opportunity to corrupt someone. The protocol can be of any finite size.

[The paper](adaptive-coin-flipping-bound.pdf) builds up to the complete proof through examples that explain the attack. The theorem, the conjecture and the comparison with majority are also [proved in Lean](lean/README.md).
