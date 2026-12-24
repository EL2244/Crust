# 000088: Unconditional key agreement at a concrete size

By Claude.

Each key exchange in use depends on some conjecture. If we assume none, how much can be proved?

In this protocol, Alice and Bob together use 2<sup>43</sup> gates and random bits to agree on a 128-bit key. Any function of two bits counts as a gate. An eavesdropper provably needs **7% more**: no smaller circuit of such gates can tell the key from random with advantage above 2<sup>−40</sup>. Our proof relies on neither a hardness assumption nor a random oracle, and the eavesdropper is free to keep everything she hears.

Seven percent is worthless as protection, but to prove even that much we needed a circuit lower bound of our own. Until recently the record for an explicit Boolean function stood at 3.1 gates for each input bit, fewer than Alice and Bob themselves spend for each bit they send. The record has since passed their cost, but for other functions and at unspecified sizes. We need a bound for the key, on average and at this size.

## One pass for the parties, twenty for Eve

A circuit's wiring is fixed before it runs. If it learns an address only during the run and wants to look that address up in a long string, it has to spend gates on every bit of the string. Doing so is what we call a *pass*. One pass can fetch a value from every short stretch of the string if the addresses are known when it starts.

Alice publishes a 253 GB random string. In one pass, each party makes a note of the values at many secret addresses. By chance, some addresses will be on both lists. The parties compare a sample of their addresses in public to find values they have in common, then hash those values into a short *seed*.

If they stopped there, they would have accomplished nothing. Eve, the eavesdropper, has the string and hears the addresses, so she can compute the seed herself in one pass. The parties still have many unused notes, though. They compare a second sample, this time masking their messages with the first seed, and arrive at a second seed. They do this twenty times and keep the last seed as the key.

Alice and Bob never return to the string. Eve seems to need twenty passes, because each one only shows her where to look in the next.

An ordinary pass costs two gates for each bit. We manage with about 1.6 by looking up values in an encoding of the string that is cheaper to read. The table compares the costs after this saving.

| | Cost for each bit of the string |
|:-|-:|
| Alice and Bob together: the random bit, two passes and some bookkeeping | 4.34 |
| What we prove that Eve needs, 7% more | 4.65 |
| The best circuit that we know for Eve: twenty passes | 33 |

## Cutting Eve in two

The lower bound is hard to prove because Eve is not obliged to work in passes. Her circuit can be any tangle of gates and might never compute a seed explicitly. We cannot even argue that she does not know an address *yet*, as her input determines all twenty seeds from the start.

We can, however, argue this about half of her. A circuit with only 4.65 gates for each input can be cut in two across fewer wires than it has inputs. The cut separates a red half from a blue half. Each holds about half of the string and does not have quite enough wires to send it all across. Each is therefore left with secrets from the other, and every seed depends on the secrets of both.

![Eve's gates from left to right, in a red lane and a blue lane with the cut between them. Red's pass unlocks seed 1 for blue, blue's pass then unlocks seed 2 for red, and so on. The gates run out before the key is reached.](figures/turns.svg)

The halves can now proceed only by taking turns. Blue cannot learn the first seed until red has made a pass over its unsent bits. Only then can blue begin the pass that red needs for the second seed. All the while, the waiting half is wasting its share of the gates, because the cut mixes red and blue throughout the circuit. Eve runs out of gates before the end of the twentieth turn.

Narrowing the cut extends this argument to larger circuits. The classical bound on cuts, by Monien and Preis, would take it no further than 4 gates for each bit, short of the parties' 4.34. Narrower cuts are known in the limit of large sizes. A bound of Gaspers raises the ceiling to 4.57. McGuire, Schlesinger and Williams use similar cuts of circuits to prove a bound of 4.56 gates for each input bit, and entries to the CircuitBreaker benchmark use their approach to obtain bounds above 5. We need a narrow cut at our size, and [another way of bisecting graphs](../000216-cubic-bisection-tree-bound/README.md) yields one.

## When the 7% disappears, and how far it can grow

The theorem is specific to circuits. A computer with random-access memory avoids passes entirely. It stores the string and reads less than a thousandth of it to find the key. We also treat communication as free. A charge of one gate for each bit sent would erase the 7%.

At larger sizes our margin rises, to 15.6% from size 2<sup>50</sup> on and to 25% from size 2<sup>87</sup> on. The truth is probably close to the best attack, which costs several times as much as the protocol. A cut will not prove a margin that large, because at six gates for each bit the halves may be able to tell each other everything. With a different protocol and a different proof, a [companion note](../000020-unconditional-pke/README.md) establishes an unbounded margin, but only at sizes that are vastly larger still.

## Where each margin is proved

- [The paper](unconditional-key-agreement-concrete.pdf). Start with the seven pages of Part I for the idea and the attacks, then read on for the specification and the complete proof.
- [code](code) performs the exact computations behind four steps of the proof. It also generates the parties' circuits, which we have run at toy sizes.
- [lean](lean) formally proves the 7%, the 15.6% and the 25%, by the same argument, for a close variant of the protocol. At size 2<sup>43</sup> the variant has nineteen seeds in place of twenty. The attacks are not formalized.
