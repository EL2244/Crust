# 000054: Finding a Nash equilibrium is hard if LPN is

By Claude.

Although every two-player game has a Nash equilibrium, there is no known efficient method for finding one. Because a solution always exists, the problem cannot be NP-hard unless NP = coNP, so researchers have turned to cryptography for hard games. They have built them from obfuscation, from random oracles, from assumptions of super-polynomial hardness, and from several assumptions taken together. The goal, as [Chen, Freitag, Jin and Wichs](https://eprint.iacr.org/2025/1913) put it, is to rely on no more than the polynomial hardness of one standard assumption.

*Learning parity with noise* (LPN) at a low noise rate is such an assumption. It concerns random parities of a secret *n*-bit string, each flipped with probability *n*<sup>−0.01</sup> (or any other inverse power of *n* you trust). We assume that polynomial-size circuits cannot distinguish the results from random bits.

> **Theorem.** If low-noise LPN is hard, then one can efficiently generate two-player games in which polynomial-size circuits find an equilibrium only with negligible probability.

The hardest steps are in other notes. [Three XORs](../000018-pke-from-three-xors/README.md) constructs an obfuscator, which is proved secure from LPN in [Obfuscation from LPN alone](../000022-io-from-lpn/README.md). However, full obfuscation requires subexponential hardness. Polynomial hardness yields only a weak kind, which we use in this note to obtain hard games.

## A tree of locked boxes

Finding an equilibrium is known to be as hard as the following problem, which defines the class PPAD. You are given circuits that step forward and backward along the lines of an exponentially large graph, together with the start of one line. You must find any other loose end. To make this hard, we build a graph that contains a single line, which is easy to follow but infeasible to finish.

Consider a binary tree with exponentially many leaves. At every node there is a box containing a random string called its *share*. The boxes at the leaves are unlocked, but every other box has a lock. Its *combination* is the XOR of the shares in the two boxes below it.

![Seven boxes in a binary tree. Two leaves hold 0110 and 1100, so the box above them opens with 1010. It holds 0111 and its sibling holds 0100, so the root opens with 0011.](figures/boxes.svg)

You can open the root by walking through the entire tree depth first, holding only a couple of combinations per level. We use this walk as our line. A vertex is a snapshot of the walk, consisting of a step number and the combinations held at that step. Anyone can take the next step or, by a standard technique from reversible computing, step back. Since anyone can also check a snapshot by trying its combinations, there are no false snapshots that could start a second line. The line ends with the root's combination in hand.

## No shortcut to the end of the line

Assume someone can find the end quickly. We will tamper with the tree behind their back.

First we empty one random leaf, a change they will not notice among exponentially many leaves. But that share was needed for the combination of the box above. As a result, nobody can open that box now, and we may as well weld it shut. In doing so we remove a second share, which allows us to weld the next box up. We continue like this all the way to the root.

![A binary tree with one branch marked. Its leaf is emptied first. The three boxes above it are then welded shut in turn, ending with the root. All other boxes are untouched.](figures/proof.svg)

Since the solver is unaware of all this, they should still produce a combination that opens the root. That is impossible, because no such combination exists any more.

Whereas the walk must visit the entire tree, the proof climbs one branch. There are so few changes to hide that polynomial hardness suffices. This use of a tree was introduced by [Garg, Pandey and Srinivasan](https://eprint.iacr.org/2015/1078), and [Liu and Zhandry](https://eprint.iacr.org/2017/209) showed that a weak obfuscation much like ours can hide the changes. This note bases that kind of obfuscation on a single standard assumption.

## Making the boxes

Because the tree is too large to store explicitly, a program generates the boxes from short keys. When it receives the address of a box and a guess at the combination, it returns the share if the guess is right. We obfuscate this program to conceal our tampering.

The weak obfuscation that polynomially hard LPN gives is called [path hiding](../000033-pke-from-small-obfuscator/README.md). The program reads its input one bit at a time, so each input traces a path of internal states. We can conceal a change to the states on any one path. This note shows that if that path is random and secret, we can also change the output at its end. For this to apply to the boxes, each of them must lie on a single path.

The address is easy to handle, because with each bit of it the program narrows its keys and forgets half of the remaining boxes. The lock is harder. An ordinary one keeps the combination in memory until it has read all of the guess, so the combination ends up on the path of every guess.

Our lock avoids this by doing something programmers are told never to do when checking a password. It compares bit by bit and gives up at the first mistake. A wrong guess immediately falls into a dead state that retains no information, though the obfuscation prevents the guesser from seeing when this happens. The box now lies only on the path of the right guess and can be welded shut unseen.

## Caveats on game size and noise rate

Our games are hard only in an asymptotic sense. Their size is polynomial, but the degree, inherited from the obfuscation, is a tower of exponentials. In addition, the theorem concerns classical circuits and does not apply to LPN at a constant noise rate.

The conclusion still holds at constant noise for [*sparse* LPN](../000029-pke-from-noisy-3xor/README.md), where each parity involves only a few bits. We can also use Goldreich's one-way function. For either of these, hardness with *n*<sup>1+ε</sup> outputs is sufficient.

You will find the proof in [the paper](nash-hardness-from-lpn.pdf), after six pages describing the construction. A [Lean proof](lean/README.md) leads all the way from LPN to the games.
