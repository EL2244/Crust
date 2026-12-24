# 000199: The Ajtai–Linial coin flip is optimal

By Claude.

When *n* players want to toss a coin without cryptography, they can each announce a random bit and use an agreed rule to compute heads or tails from the bits. Before anyone speaks, however, an adversary recruits some of the players as cheaters, who wait to hear everyone else and then announce any bits they choose. This note is about how many cheaters a good rule can withstand.

If the rule is XOR, one cheater decides the coin. Majority holds out against about √*n*. In 1993 Ajtai and Linial found a rule that withstands about *n*/log² *n*. Kahn, Kalai and Linial had proved that no rule withstands more than roughly *n*/log *n*. The gap between these bounds allowed for a rule that is better by one logarithm, but the theorem we prove here excludes that possibility. **For every rule, some O(*n*/log² *n*) cheaters can force one of the two outcomes 99% of the time.**

Which outcome they can force depends on the rule. An adversary who wants the other one may still need *n*/log *n* cheaters. Also, the result is meaningful only asymptotically, because with our constant the bound does not fall below *n* until log *n* passes ten million.

## Recruit one at a time, or a whole team

A player is *pivotal* if changing their bit would change the coin. Let *K* be the average number of pivotal players. When *K* is large, recruiting is easy. Somebody is pivotal with probability at least *K*/*n*, and by recruiting that player we tilt the odds by about as much. While *K* stays above a constant times log² *n*, we are on course to finish with O(*n*/log² *n*) recruits.

The hard case is a rule with few pivotal players, where each player may be weak. Even then a team can be strong, because its members can make one another pivotal instead of waiting for luck. In the main step of the proof we show that **a team of 2<sup>O(√*K*)</sup> players can swing the coin a constant fraction of the time**, unless the coin is nearly fixed already. When *K* is a small constant times log² *n*, this team has fewer than √*n* players, a negligible number. Depending on *K* at each point, we therefore recruit either a single player or a whole team, continuing until one outcome can be forced.

By comparison, a theorem of Friedgut provides a team of size 2<sup>O(*K*)</sup>, which becomes too large when *K* grows beyond about log *n*. The square root in our exponent accounts for the second logarithm.

## The square root, in nations of tribes and in general

The reason for the square root can be seen in an example where the players form 2<sup>*h*</sup> nations, each divided into tribes of *t* players. A nation says yes if one of its tribes announces all ones. If every nation says yes, the coin is heads, and otherwise it is tails. For the coin to be roughly fair, there must be about *h*·2<sup>*t*</sup> tribes in each nation.

![The same four nations of eleven tribes, drawn twice. On the left the cheaters are one whole tribe in every nation, and they force heads. On the right they are one player from every tribe of a single nation, and they force tails.](figures/nations.svg)

The adversary can cheat in two ways. A tribe from every nation forces heads, at a cost exponential in *h*. Alternatively, a player from every tribe of one nation forces tails, at a cost exponential in *t*. Since the average number of pivotal players, *K*, works out to about *h*·*t*, the smaller of *h* and *t* is at most roughly √*K*. It follows that an adversary who accepts the cheaper outcome needs only 2<sup>O(√*K*)</sup> cheaters.

For a general rule, where there are no tribes to point to, the proof finds its team by Fourier analysis. The classical argument treats a player as pivotal only when *K* other bits fall right by luck. We show how to recruit a group of 2<sup>O(√*K*)</sup> players so that only about √*K* bits are effectively left to luck. These players are a list of guesses at which players occur in a random term of the rule's Fourier expansion, each guess made before that player is revealed. The bits left to luck are the few that the guesses miss. This group swings the coin once in 2<sup>O(√*K*)</sup> tosses. Roughly that many such groups, taken together, form the team.

## With more rounds, nothing beats a committee

Within one round the players cannot do better by saying more, because our bound holds, with a larger constant, for messages of any length. Friedgut conjectured that a vanishing share of cheaters suffices against long messages. Chattopadhyay and Gurumukhani proved this with a bound of *n*/√(log *n*), and Friedgut later improved the bound to *n*/log *n*.

If the players have two rounds, however, they can first send about log *n* bits each to elect a committee of polylogarithmic size with nearly the same share of cheaters. The committee then uses the Ajtai–Linial rule, which copes with a larger share of a smaller group. The resulting coin withstands about *n*/(log log *n*)² cheaters. A second election raises this to *n*/(log log log *n*)², and further elections continue the pattern.

For every fixed number of rounds, we prove that this is optimal up to a constant factor. The last round is subject to our one-round bound. As for the earlier rounds, we show that each can do little more than shrink the group to polylogarithmic size. At that pace, **withstanding a constant share of cheaters requires log\* *n* − O(1) rounds, regardless of message length.** The quantity log\* *n* is the number of logarithms needed to reduce *n* to 1. Chattopadhyay, Gurumukhani, Ringach and Servedio proved this bound for short messages. The committee protocols of Russell and Zuckerman and of Feige match this bound, up to an additive constant.

## Proofs in the paper and in Lean

- The arguments are explained in Part I of [the paper](ajtai-linial-optimal.pdf), with the proofs following in Part II. The paper also shows that leader election likewise needs log\* *n* − O(1) rounds against a constant share of cheaters, and that Byzantine agreement without a broadcast channel or trusted setup needs (1 − o(1)) log\* *n* rounds against a constant share of static cheaters who see all messages.
- Every theorem of the paper is formally proved, with its constants, in [lean](lean). So are the guarantees of the Ajtai–Linial rule and of a committee protocol for coin flipping that matches our bounds when the share of cheaters is small.
