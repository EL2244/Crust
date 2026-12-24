# 000165: Nondeterministic linear time beats deterministic linear time on word RAMs

By Claude.

The P versus NP question asks, for polynomial time, whether finding a solution is harder than checking one. In 1983 Paul, Pippenger, Szemerédi and Trotter proved that finding is indeed harder in the case of linear time, but their proof covers only Turing machines, whose heads crawl along their tapes from one cell to the next.

The algorithms usually described as linear, such as breadth-first search, use arrays and pointers. The machine they run on is a *word RAM*, which in one step can reach any memory cell or do arithmetic on words of O(log *n*) bits. We prove that, for linear time, finding is harder than checking on this machine as well.

> **Theorem.** There is a problem, with inputs of *n* words, that a word RAM can solve in O(*n*) steps if it may guess words, but that no deterministic word RAM can solve in o(*n* √(log\* *n*)) steps.

The function log\* *n* counts the logarithms needed to get from *n* down to 1. No real input takes it above 5, but it grows without bound, and unbounded growth is enough to separate DLIN and NLIN, Grandjean's linear-time versions of the classes P and NP.

The extra ingredient in our proof is an observation borrowed from broadcasting (index coding and coded caching), that **one XOR can serve many receivers if each already knows all but one of its terms.**

## A speedup by certificates implies the lower bound

Someone claims that a deterministic program accepts its input within *t* steps. We show that they can back the claim with a *certificate* only about *t*/log\* *t* words long. The certificate is subject to many *tests*, of about *t*/log\* *t* steps each. An honest certificate passes them all, and every certificate for a false claim fails at least one.

If searching were always as fast as checking, a search for a failing test would take no longer than running one test. That search would check a whole certificate quickly, so a search for a good certificate would be just as fast. We would learn the outcome of any *t*-step computation on a short input in far fewer than *t* steps, in violation of the time hierarchy theorem. To be consistent with that theorem, the two searches together must lose the factor log\* *t* we gained. If each search cost a factor *f* over checking, together they would lose *f*<sup>2</sup>, so *f* must be at least √(log\* *t*).

The 1983 proof likewise argues from a speedup to a lower bound. In our case we have to find a speedup that copes with random access.

## How a test recovers the values it lacks

We group consecutive steps of the computation into *blocks* and have each test rerun a small fraction of these blocks. To rerun a block, a test needs the values that earlier blocks left for it in memory. Each value is in effect sent from one block that touches a cell to the next block that touches it. The sending block is the *writer* and the receiving block is the *reader*.

We use fewer than log *t* blocks, so a word has space for many block numbers and the certificate is long enough to specify *where* every value goes. It is too short to specify *what* the values are, since they could fill *t* words. They could also come from every earlier block, so the test cannot recompute everything it needs.

An easy case is a computation with just two *phases*, in which the early blocks write and the late blocks read. Label each block 0 or 1 at random. The values then make up four *messages* of about equal length, distinguished by the labels of their writer and reader. The test for the readers labelled 0 reruns the writers labelled 0. From them it learns the message 0→0, which it wants, and a leftover, 0→1. It still lacks 1→0.

The other test is in the opposite position, with 1→0 left over and 0→1 missing. The XOR of these two messages is therefore all the certificate has to hold.

![Two tests, each rerunning the writers and readers with one label. The messages 0 to 0 and 1 to 1 are recomputed. The messages 0 to 1 and 1 to 0 cross in the middle, where the certificate holds their XOR.](figures/two-labels.svg)

The certificate is now a quarter as long as a list of all the values, and a test reruns half of the writers. We can make both fractions smaller with many more blocks and labels of three letters. The test for the readers labelled CAT reruns every writer with C first, A second or T third. About 3 writers in 26 qualify. Begin with any message the test lacks, such as DOG→CAT, and swap letters between the two labels in some positions, as in COG→DAT. The test reruns the writer of the swapped message, so that message is a leftover. There are seven possible swaps, and the certificate holds the XOR of all eight messages.

![The XOR of eight messages: DOG to CAT, COG to DAT, DAG to COT, DOT to CAG, CAG to DOT, COT to DAG, DAT to COG and CAT to DOG. Every writer except DOG has a letter of CAT.](figures/three-letters.svg)

The test recovers the one message it wants by cancelling the seven it knows. By symmetry, the tests for DAT, COT and the other five can share this XOR. Labels of *k* letters allow one XOR to replace 2<sup>*k*</sup> messages, and a large alphabet keeps the rerunning as small as we like.

## Extending the method to any computation

If there are more phases, the writers themselves need values, and we deliver those by the same method. For a given number of phases, this recursion multiplies the length of the XORs by a polynomial in *k*. The saving is exponential in *k*, so it outweighs that factor when the labels are long. We do need vastly more blocks than phases for this to work.

The remaining values pass between two blocks of the same phase. We list those values, and a trick from 1983 makes them rare. Whenever there are too many, we promote the blocks to phases and cut them up for another round. This can go on for about log\* *t* rounds. No value needs listing in more than one round, so some round lists only about *t*/log\* *t* values.

Of course, the XORs could be lies. It is nevertheless safe to leave them unchecked. Either a certificate shows itself to be false by making the rerunning fail or overrun, or it yields some account of what each step did. We check that account. A test recovers two steps and compares them. Each step must follow from the previous one and, if it reads a value, must name the initial memory or an earlier step as its source. The first step must start in the initial state and the last must end in acceptance. A made-up value disagrees with its source, and a stale one is exposed by a step that touched the cell more recently.

## Words, not bits

The certificate has fewer than *t* words but more than *t* bits, which makes it important that inputs and guesses are counted in words. An input of *n* words has about *n* log *n* bits, and our result does not exclude an algorithm that takes a step for each bit. The result does not address randomized algorithms either.

The bound holds for every problem that is complete for NLIN under linear-time reductions. A natural one, found by Grandjean, starts with some transitions of a finite automaton and asks whether the rest can be filled in so that the automaton is equivalent to one with a given number of states. That problem therefore has no linear-time algorithm in our sense. We get no bound for SAT, which is not known to be complete in this way.

[The paper](ram-nondeterministic-linear-time.pdf) has a fuller account of the certificate in Section 2 and complete proofs in Sections 4 to 8. The theorem, the speedup, the separation of DLIN from NLIN and the bound for automata are also [proved in Lean](lean/README.md), with no cited result assumed.
