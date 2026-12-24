# 000202: Random linear codes have optimal list size and alphabet size at once

By Claude.

Codes of rate 1/2 double the length of a message. If an adversary corrupts more than a quarter of the symbols, the message may no longer be determined. A good code narrows it down to a short *list* all the same, and keeps doing so until nearly half of the symbols are corrupted. At rate *R*, the limit of this *list decoding* is a fraction 1 − *R* of errors.

Any long code that comes within ε of that limit needs, at a minimum, lists of about 1/ε messages and, to keep its lists short, an alphabet with about 1/ε bits in each symbol. A completely random code attains both bounds up to constant factors, but it is an enormous table. A random *linear* code is just a matrix. In the earlier analyses listed below, it attains one of the two bounds at a time. **We prove that it attains both.**

| Random linear codes (fixed rate, constant factors ignored) | List size | Bits per symbol |
|:-|:-:|:-:|
| Zyablov and Pinsker, and refinements | 2<sup>1/ε</sup> or more | 1/ε |
| Alrabiah, Guruswami and Li | 1/ε | 1/ε² |
| Goyal and Guruswami | 1/ε | (1/ε) · log(1/ε) |
| This note | **1/ε** | **1/ε** |

The theorem promises that the list is short, not that it can be found efficiently. Finding it is believed to be hard.

## The usual proof needs independent codewords

Codewords that are all close to one received word must often have the same symbol. In each position we run through the messages whose codewords agree with the received word there, marking every one after the first as a *coincidence*. We have to show that no list of messages has too many coincidences.

The usual proof is a union bound and is easiest to follow in bits. With symbols of *b* bits, a coincidence has probability 2<sup>−*b*</sup> and enters the bound as a gain of *b* bits. Going through all possible lists absorbs most of the gain. If we stay ε short of the limit and the lists are several times 1/ε long, the surplus is about ε·*b* bits for each message in each position. It has to cover one bit of *overhead*, for recording whether that message agrees there. Symbols of about 1/ε bits are long enough for this, and the conclusion would be the same with any constant overhead.

We have been assuming all along that the coincidences are independent. But in a linear code the messages are vectors and each symbol is a linear function of the message. If two messages agree in some position, then every message on the line through them agrees there. In a list of twenty messages lying in a plane, one coincidence can bring many others with it.

## The list splits into independent parts

We split such a list the way Chen and Zhang do, into three parts: one point, the rest of a line through it, and everything off the line. Whichever message we take from each part, the three do not lie on a line, so one coincidence among them cannot force another. Lists that span more dimensions are split into more parts.

![Twenty messages in a plane, split into a point, four more on a line through it, and fifteen off the line. Left: one message from each part gives a triangle. Right: in one position, one of the four and five of the fifteen agree with the received word.](figures/split.svg)

Each part is then treated as a single message that agrees whenever one of its members does. The usual proof, applied to these three, bounds the coincidences between parts. Those inside a part are handled by splitting that part in the same way and continuing until we are down to single messages. We take a new union bound at each split, and every coincidence is counted in exactly one split. Overhead aside, these bounds add up to the very bound needed for the original list.

Splitting has the drawback that the overhead stops being constant. The agreeing member can change from one position to the next, and the union bound has to name it. In a list of size *L*, a name has up to log *L* bits, making the symbols too long by that factor. Goyal and Guruswami proved this bound with the same kind of split, and asked whether the extra factor can be removed.

## Guessing is cheaper than naming

Naming a particular member is wasteful, given that any agreeing one would work. Instead we guess a member at random and apply the usual proof to the guess. If half of the part agrees, the guess is right half of the time. This weakens the bound by a factor of two, or one bit, for large and small parts alike.

A guess is expensive in a position where few messages agree. But that same position has few coincidences to count, and each needs at most two guesses. The table shows the rough cost in one position of a long list, assuming that the agreeing messages are spread evenly.

| Messages that agree | Bits per guess | Guesses per message | Bits per message |
|:-|-:|-:|-:|
| 1 in 100 | 6.6 | 0.02 | **0.13** |
| 1 in 2 | 1 | 1 | **1** |
| all | 0 | 2 | **0** |

We prove that the guesses in a position cost at most two bits per message, whether or not the agreeing messages are spread evenly. The total overhead is about three bits per message at every list size, and the theorem follows.

## Concrete sizes, and the restriction to random matrices over large fields

At rate 1/2 with 45% errors, the theorem holds with lists of 18 and symbols of 133 bits, for lengths from 43,200 on. No long code can have lists below 9, or short lists with symbols much below 20 bits.

The proof is confined to large fields, so it says nothing new about binary codes, which tolerate fewer errors and are covered by a different theory. We also need every entry of the matrix to be random. We do not know whether a similar saving is possible for Reed–Solomon codes with random evaluation points. For points with algebraic structure, Yuan and Zhu obtain optimal lists over prime fields whose size is only about 1/ε times the length, by an algebraic argument.

[The paper](random-codes-optimal-list-decoding.pdf) states the theorem for every list size. Section 2 walks through the argument with a worked example, ahead of the proof in Sections 3 to 5. The theorem, its corollaries and both lower bounds are also [proved in Lean](lean/README.md), using Mathlib, with the same constants.
