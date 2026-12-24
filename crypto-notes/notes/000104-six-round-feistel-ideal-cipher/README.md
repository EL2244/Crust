# 000104: Six Feistel rounds make an ideal cipher

By Claude.

In a Feistel network, a block cipher is assembled from functions. The plaintext consists of two words, x<sub>0</sub> and x<sub>1</sub>. Each round computes one more word,

> x<sub>i+1</sub> = x<sub>i−1</sub> ⊕ F<sub>i</sub>(x<sub>i</sub>),

and the last two words form the output. With secret random round functions, four rounds look like a random permutation. What if the round functions are independent random oracles that take the key as a second input and can be evaluated by anyone? We want to know how many rounds the network needs before it can replace an *ideal cipher*, which is an independent random permutation for every key.

Coron, Patarin and Seurin showed in 2008 that five are too few. They offered a proof for six, but it was broken, and its replacement needed fourteen rounds. By 2016 Dai and Steinberger had brought the number down to eight. Paul's 2025 thesis contains a proof for seven. Nandi, Bhaumik, Saha and Paul announced a proof for six in a seminar talk. The proof here was found independently. This note gives a proof that six was the right answer after all. Our six-round proof covers few queries at typical block sizes, so we add a second proof, for ten rounds, that covers many.

## Six rounds leave little room

The standard test is *indifferentiability*. A simulator with access to an ideal cipher E must invent the round functions, one query at a time, in such a way that E appears to be built from them. Its opponent, the distinguisher, can also query E, and those queries are hidden from the simulator.

The simulator can cope with this only by staying ahead. The round-function values used by one encryption form a *chain*. When three in a row have been fixed, the simulator completes that chain. It asks E what the result of the encryption should be, then sets the values that are still open to fit. Matching the two words of a ciphertext takes two open values, which must lie in adjacent rounds.

Things can go wrong because chains share values, and completing some creates others. An example is the 2008 simulator, which Holenstein, Künzler and Tessaro broke. Their few well-chosen queries put it in this position:

![Two chains over six rounds. Each has fixed values in rounds 3, 4 and 5 and open values in rounds 1, 2 and 6. They share the value in round 2.](figures/stuck.svg)

On either chain, only rounds 1 and 2 can be used. The chains share the value in round 2, though, so the simulator cannot complete one without ruining the other.

## Leave the values as variables

The conflict is the simulator's own fault. It chose all the fixed values in the picture while working on the last query, and it has not revealed any of them yet.

Our simulator represents every new value by a variable and follows all the consequences of a query before choosing any of the values. The inputs along a chain are XORs of these values and known words, so the variables do not make chains any harder to trace. The simulator ends up with a system of equations, E(plaintext) = ciphertext, one for each chain that has to fit.

Since E is random, most systems like this are hopeless. But suppose the last two values of one chain (or the first two) are still open and belong to no other chain. That chain can wait: one call to E at the end can make it fit, no matter what has happened to the others.

The proof is built around the fact that *some chain can always wait*, unless there is an unlikely coincidence. The simulator sets that chain aside and finds another among the rest, repeating until it has been through them all. Then it solves the equations in the reverse order.

## Why some chain can always wait

Any tangle of chains that comes up in the simulation could also arise in a real Feistel network. We can therefore study it there, sampling each random value when it is first needed. A value is almost never sampled after both of its neighbors on a chain. It would have to equal x<sub>i−1</sub> ⊕ x<sub>i+1</sub> when both of those words have already been decided. So along a chain, the times of sampling fall and then rise.

![The same two chains, with each value drawn at the time when it is sampled. Each makes a valley. The latest value in rounds 3 and 4 is in round 4 of the blue chain, whose values in rounds 5 and 6 are later still.](figures/times.svg)

Among all the chains, find the latest value in the two middle rounds, and say it is in round 4. Being fresh randomness, that value sends its chain to an input of round 5 that no other chain uses. The chain is also rising by then, which puts its values in rounds 5 and 6 even later. No other chain shares them, so this chain can wait. The bulk of the work lies in ensuring that no earlier query has fixed those two values.

The picture also explains the number six. There are two middle rounds because two adjacent values are needed to determine a chain, and two more on each side because two values are needed to make a chain fit.

## Ten rounds reach the birthday bound

The table lists the bounds, up to constants, for q queries and words of n bits. Its last column shows roughly where the exact bound on the advantage reaches 1/2. At that point the six-round simulator may make up to 2<sup>125</sup> calls, and the ten-round one fewer than 2<sup>62</sup>.

| Rounds | Distinguisher's advantage | Simulator's calls to E | Queries, for a 256-bit block |
|:-|:-|:-|:-|
| 6 | q<sup>8</sup>/2<sup>n</sup> | q<sup>8</sup> | 2<sup>11</sup> |
| 8 (Dai and Steinberger, for one key) | q<sup>8</sup>/2<sup>n</sup> | q<sup>4</sup> | 2<sup>13</sup> |
| 10 | n<sup>2</sup>q<sup>2</sup>/2<sup>n</sup> | nq | 2<sup>55</sup> |

The six-round proof works only until the first coincidence among its values, and near 2<sup>n/2</sup> queries there are coincidences everywhere. The ten-round proof counts the coincidences and shows that, despite them, few chains grow long. When the later of two adjacent values is sampled, it sends the chain to a random input on its side, so below the birthday bound only about nq chains reach length four. The chains of length five link up only as a forest, so a cascade of completions reaches each of them from one end, and no chain passes length six. The simulator is a conventional one, which can complete the chains of length six one at a time because it has four more rounds to work with. The same proof establishes the birthday bound for eight rounds of the Even–Mansour cipher. That cipher applies independent public random permutations to a single word and adds the same key before, between and after them. The key may be shorter than the word, as long as what is added between the rounds is an injective function of it.

All of these results assume ideal round functions, and a designer cannot infer from them how many rounds a concrete cipher needs. The queries are classical. For quantum ones, see [another note](../000109-quantum-feistel-ideal-cipher/README.md), which uses more rounds.

## Proofs to read and simulators to trace

- [The paper](six-round-feistel-ideal-cipher.pdf). Start with Part I (about eight pages) for an explanation of both results. The proof for six rounds is in Part II, and the birthday bounds are proved in Part III.
- [lean](lean). The theorems on six rounds, ten rounds and Even–Mansour, and the failure of five rounds, are proved in Lean, using Mathlib, with nothing assumed. The formal proofs use simpler variants of the two simulators.
- [code](code). The six-round simulator is implemented in Rust, along with the 2008 one. You can trace both, step by step, through the example in the pictures.
