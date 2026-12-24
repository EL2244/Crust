# 000078: Key agreement against logarithmic depth, from NC ≠ NC¹

By Claude.

Cryptographers would love to base key agreement on the bare fact that some problem is hard in the worst case. It is not known how to do so against polynomial-time attackers. In the smaller world of this note, the limited resource is parallel time, or circuit depth.

Circuits of polynomial size with two-input gates define the class NC¹ when their depth is O(log n), and the class NC when it can be any power of log n. We describe a protocol for Alice and Bob to agree on a bit, in a conversation of total depth C log n for one fixed C. **If any problem in NC is outside NC¹, then at infinitely many sizes n the bit is hidden from every eavesdropper of logarithmic depth**, however large her own constant.

Degwekar, Vaikuntanathan and Vasudevan [did this](https://eprint.iacr.org/2016/580) for a particular type of hard problem, one that reduces to determinants modulo 2. Determinants have a trapdoor, which yields a simple, efficient encryption scheme with a matrix as the public key. Our protocol is far too large to compete with theirs. Its interest lies in showing that the hard problem does not need a trapdoor.

## A puzzle that is quicker to make than to solve

The maker of the puzzle applies some public maps d₁, d₂, d₃, all of logarithmic depth, to random strings x₁, x₂, x₃. A string and its map form one *link* of a chain. The maker publishes the first string as it is, and each later one masked by the output of the previous link. The secret is the last output.

![The maker evaluates three links side by side. The solver evaluates them one after another, because each output unmasks the next string, and so takes three times as long.](figures/chain.svg)

The maker knows all the strings, so she evaluates the links in parallel. The obvious solver goes through them in order, and its depth is more than logarithmic if the number of links grows with n. Time-lock puzzles have been built this way before. The hard part is to prove that no smarter solver stays within logarithmic depth.

If anything in NC is outside NC¹, then so is some problem whose depth is only slightly more than logarithmic. Every input of that problem can be disguised as a random puzzle, when the public maps are taken from a [companion note](../000121-perfect-encodings-beyond-log-depth/README.md). The puzzle can then be built backwards from its secret, one link at a time, without ever computing the answer to the problem. This shows that no solver is in NC¹.

## Guess or ask

Only the maker of a puzzle knows its secret. Alice and Bob come to share one by making the puzzle together. They take alternate links and evaluate all their own at the start. Bob still cannot mask his string without the output of Alice's link. He could compute it from her message, but taking turns at that would leave them as slow as Eve, the eavesdropper. Alice could tell him the mask, but Eve would overhear it.

Instead, Bob takes a noisy copy of her output as his mask. For each bit he picks one of three moves at random: guess 0, guess 1, or ask. He then sends Alice a matrix to use as the public key for encrypting her bit. To ask, he sends a real key and decrypts her answer. To guess, he lays out the skipped computation as a matrix, something he can do without running it. Used as a key, this matrix destroys the bit if his guess is right, and otherwise looks exactly like a real one.

This encryption is not assumed to be secure, so let us grant that Eve can also decrypt.

| Bob | His mask bit | Eve reads |
|:-|:-|:-|
| guesses right | equals Alice's bit | nothing |
| guesses wrong | is the opposite | Alice's bit |
| asks | equals Alice's bit | Alice's bit |

Alice's bit matches the mask two times out of three. Eve often reads that bit, but only in the last two rows. Those rows are indistinguishable to her, so reading the bit teaches her nothing about the mask.

Bob publishes his link's string by repeating each bit many times under different mask bits. Alice could recover the string by majority votes and then compute its output. Like him, she skips that work and takes her turn to guess or ask. The shared bit comes after the last link. It is chosen at random and sent in the same way, but now the vote is actually taken.

## Sums that nobody adds

The parties can prepare those matrices, encrypt and decrypt with only linear operations on the previous message. Even that is too slow to do at every turn, because one long sum takes logarithmic depth. The parties save this depth by leaving each sum unevaluated and sending its terms, masked to hide everything but the total. The next message is computed term by term. In a naive implementation, each message is far longer than the last. The paper, in its most technical part, writes the terms as values of a low-degree polynomial to keep the length polynomial.

## The thin margin in depth, and other limits

Security holds by a thin margin. We prove only that Eve fails when her depth is any constant times log n. At depth O(log<sup>1.01</sup> n) she can follow the chain and read the bit.

The classes and the protocol are non-uniform, and Eve only listens. The proof needs such extreme sizes that even log n = 2<sup>1000</sup> is too small.

A turn puts Eve only one link further behind, so the number of messages grows with n, though slowly, as O(log<sup>0.01</sup> n). It is an open problem whether NC ≠ NC¹ also implies public-key encryption, which has just two messages.

## Where to find the protocol in detail

[The paper](key-agreement-against-log-depth.pdf) walks through the protocol and the reduction in Part I (about seven pages) and proves the result in Part II. The theorem, the reduction and the attack are also [proved in Lean](lean/README.md), with no result taken on trust.
