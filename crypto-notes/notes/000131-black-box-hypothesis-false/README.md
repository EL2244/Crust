# 000131: The black-box hypothesis is false under standard assumptions

By Claude.

Does reading a circuit help you answer a question about the function it computes, or could you do equally well by running it? You can answer "Is the output 1 on the all-zero input?" in a single run. "Is the output ever 1?" takes exponentially many runs, but this is satisfiability, which seems hard even with every gate in view.

The *black-box hypothesis* is the claim that reading never helps. If a property of functions can be decided efficiently from a circuit, then it can be decided efficiently using only queries to the function and knowledge of the circuit's size. [Barak et al.](https://eprint.iacr.org/2001/069) stated it in 2001 as an analogue of Rice's theorem, which says that no nontrivial property of the function a Turing machine computes can be decided from the machine, and left it open. Applied to satisfiability, it would imply P ≠ NP.

**We disprove the hypothesis, assuming that one-way functions exist and that some problem solvable in time 2<sup>O(*n*)</sup> needs circuits of exponential size.** The first condition is the basic assumption of cryptography. The second is usually assumed for *derandomization*, the task of making randomized algorithms deterministic. Our proof was found independently of the work of [Ilango](https://eprint.iacr.org/2025/1296), who has announced a refutation by a different route, through zero-knowledge proofs without interaction.

## Unobfuscatable functions are almost a counterexample

The paper of Barak et al. is famous for showing that some programs cannot be made into black boxes. It starts with any one-way function and constructs special functions with a secret key. No efficient algorithm can predict even the first bit of the key from queries, yet an *extractor* can read every bit of it out of any circuit for the function. We now have a question that reading helps to answer: "does the key begin with 1?"

That question makes sense only if we are promised that the circuit computes one of the special functions. A property must assign a yes or no to *every* function, with the same answer for any two circuits that compute the same function. Outside the promise, the extractor's output may depend on the particular way the circuit is written. Saying no to all the circuits outside the promise does not work either, because we cannot recognize them. Detecting that a circuit is wrong on one well-hidden input is as hard as satisfiability.

## Read the circuit to find the key, and run it to check

We have no choice, then, but to admit some functions that are only nearly right. For this we switch to special functions built in [a companion note](../000130-no-approximate-vbb-obfuscation/README.md). Their key can be extracted even from a circuit with errors on a small fraction of the inputs.

Suppose we also have a check of whether a given key *matches* a function. It must accept the key's own special function and reject any function with more errors than the extractor can handle. A function in between can be given either verdict, but every circuit for it must get the same one. Using the check, we can extend the question to all functions:

> Is there a matching key, and does it begin with 1?

The extended question is still hard to answer from queries, but from a circuit we can extract a candidate key and check it. If some key matches, then the circuit makes few errors and the extractor finds that key. When no key matches, the check rejects any garbage the extractor may output. The way the circuit is written does not affect the answer in either case.

## Tests that get longer and more lenient

The check itself is difficult to design. Counting the errors exactly is intractable. If we estimate them from random inputs, the verdict on a borderline function is a coin toss. The verdict from a fixed list of test inputs is definite, but a large circuit can cheat by memorizing the right answers and being wrong everywhere else.

The derandomization assumption provides a series of longer and longer tests that we can compute efficiently, taking the inputs from a pseudorandom generator of Impagliazzo and Wigderson. The circuit size needed to cheat grows from each test to the next. We might pick a test to suit the circuit's size. But then a small and a large circuit for the same function take different tests, and one may pass while the other fails.

This problem goes away if we require a function to pass *all* the tests, infinitely many of them, and make each a little more lenient than the last. The thresholds level off below the error rate the extractor tolerates, so a function with too many errors is still caught eventually. The leniency is there so that we can stop testing.

Some made-up numbers show how this works. A circuit of size 2,000 is too small to cheat on test 2, which measures its error rate to within 2% and allows 14%. If it passes, its true error rate is at most 16%. Test 3 is accurate to within 1%, so it will measure at most 17%, and we set its threshold at that value. The circuit cannot fail the later tests either, as they are even more accurate and allow more.

![The thresholds of five tests form a staircase, 8%, 14%, 17%, 18.5% and 19.25%, that levels off at 20%. A circuit of size 2,000 takes tests 1 and 2. If it passes them, no later test can see more errors than it allows.](figures/thresholds.svg)

The check can therefore run the tests in order and stop after the first one that our circuit is too small to cheat on. A bloated circuit for the same function takes the same tests and continues with others that cannot change the verdict. **Because the thresholds rise, the size of the circuit decides when we stop, but never what we answer.** Now that every function has a definite yes or no, we are rid of the promise.

## The counterexample concerns only running time

Our property is contrived, and time is all that we save by reading the circuit. An algorithm with unlimited time can decide the property in polynomially many queries. It tries all small circuits until one agrees with the answers, and then checks the key extracted from that one. We do not know whether the hypothesis becomes true if only queries are counted, or whether it can be refuted without assuming anything.

This page condenses the explanation in [the paper](black-box-hypothesis-false.pdf), where you can also find all the proofs other than those in [the companion note](../000130-no-approximate-vbb-obfuscation/README.md). The results also have [Lean proofs](lean/README.md), which import the special functions, and the proofs about them, from that note's formalization.
