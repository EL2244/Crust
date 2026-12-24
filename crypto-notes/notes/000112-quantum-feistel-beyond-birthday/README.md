# 000112: Feistel networks resist quantum queries far beyond the birthday bound

By Claude.

In a Feistel network, random functions are put together to form a block cipher. Each round has one secret table of *B* random entries, and you can regard these tables as the key. During a round, one half of the block picks an entry, which is XORed into the other half. An attacker with unlimited time can break the cipher with about as many queries as the tables have entries. This is approximately the true limit of classical security, since as few as six rounds resist nearly *B* queries.

When the attacker may encrypt and decrypt in superposition, the guarantees proved for a constant number of rounds are lower. [Carolan](https://eprint.iacr.org/2025/1734) showed that seven rounds resist *B*<sup>1/6</sup> queries, and [another note here](../000110-quantum-secure-luby-rackoff/README.md) shows that five resist *B*<sup>1/3</sup>. Both results are below the birthday bound, *B*<sup>1/2</sup>.

We prove that **for every ε > 0, a network with O(1/ε) rounds resists *B*<sup>1−ε</sup> quantum queries.** A quantum attacker facing enough rounds thus needs almost as many queries as a classical one. The theorem has enormous constants and should be understood as showing what can be done in principle.

## From superpositions to collisions

A classical proof follows the attacker's list of queries. A superposition leaves no list, yet the attacker's advantage is still bounded by a sum of classical biases. This is because, after *Q* queries, the probability that the attacker accepts is a polynomial of degree 2*Q* in the plaintext–ciphertext pairs (the polynomial method). Think of each term as the bias of an XOR that takes one bit from the encryption of each of *t* plaintexts, where *t* goes up to twice the number of queries.

The number of terms is exponential in *t*, so we need biases that are exponentially small in *t*. Each plaintext must contribute its own power of 1/*B*. The power can be small, because running several networks in a row multiplies their biases.

It is reasonable to expect such small biases. When two plaintexts read the same entry, we say they *collide*. If a plaintext collides with no other in the round that generates its bit, then that bit is fresh and random, and the XOR is unbiased. So a bias needs all *t* plaintexts to collide. If each collision were a separate coincidence, with probability about *t*/*B*, the proof could end here.

## Rare keys make collisions in bulk

A subspace of 1,024 half blocks gives rise to a grid of a million plaintexts, each with both halves in the subspace. If every table happens to be zero on that subspace, the plaintexts never leave the grid, and they all collide in every round. A thousand lucky entries in each table have made a million plaintexts collide. The keys that do this are far too rare to help an attacker, but on large grids they make the sum too big.

![Plaintexts as paths through six tables. On the left, a grid of 16 plaintexts stays within 4 entries of every table. On the right, four plaintexts separate, and it takes two coincidences to pair them up again.](figures/peeling.svg)

## Under almost every key, someone reads an entry alone

We therefore discard those keys before taking the sum. A key counts as *good* if every set of up to *B*<sup>1−ε</sup> plaintexts has a member that reads some entry alone. That entry sends the plaintext to a random place, and only through a coincidence of its own can it rejoin the others. Now set it aside, repeat the argument for a member of the remaining set, and keep going. **Under a good key, collisions cannot come in bulk.**

The main job is proving that almost every key is good. Notice the order of the quantifiers. A classical proof shows that for each list of queries, most keys are good. We show that most keys are good for all lists at the same time, so we can discard the bad ones before the attacker has asked anything. We took the idea from Siegel's hash functions, in which an expander graph picks the entries. [Thorup](https://arxiv.org/abs/1311.3121) made that expander out of random tables, and [Döttling, Malavolta and Pu](https://eprint.iacr.org/2020/1508) used the idea to build quantum-secure pseudorandom functions. For us, the cipher's own rounds are the expander. Under almost every key, many plaintexts cannot crowd into a few entries of every table for many rounds in a row. A union bound then shows that a set whose members all keep colliding needs more luck than there are sets to try.

## Many rounds, perhaps more than security needs

The argument we have sketched takes O(1/ε<sup>2</sup>) rounds. On a block of about a million bits, this comes to tens of thousands of rounds just to reach the birthday bound. The O(1/ε) result needs one more argument, and its constants are worse: it takes 10<sup>6</sup>/ε rounds.

The method cannot go below the order of 1/ε rounds, because it proves something stronger than security. It shows that the whole codebook is statistically close to the codebook of an *exactly* *B*<sup>1−ε</sup>-wise independent cipher, and this is false with fewer rounds, by the argument behind Siegel's lower bound for hash functions. Security itself may take far fewer. Even on six rounds, no quantum attack known to us uses much less than *B* queries.

Larger tables allow more queries. In an *unbalanced* network, nearly the whole block picks the entry, so a table is almost the size of the codebook. We show by the same method that an unbalanced network on *N* plaintexts can resist *N*<sup>1−ε</sup> quantum queries, in O(1/ε<sup>3</sup>) rounds and with much smaller constants. For instance, 1,547 rounds on an 880-bit block resist 2<sup>439</sup> quantum queries, about the square root of the codebook, with advantage below 2<sup>−300</sup>.

## Where the bounds are proved and evaluated

- [The paper](quantum-feistel-beyond-birthday.pdf). Its first five pages are an overview of the argument, and the full proofs follow.
- The theorems, both counts of rounds for balanced networks and the paper's table of unbalanced networks are proved formally in [lean](lean), with nothing assumed. How long the words of a balanced network must be is estimated on paper only.
- A short program in [code](code) evaluates the bound for the unbalanced networks.
