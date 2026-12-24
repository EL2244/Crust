# 000160: Circuits of size *t* have depth about *t*<sup>3/4</sup>

By Claude.

Making a Boolean circuit as fast as possible, when hardware is free, means minimizing its *depth*, the length of its longest path. The gates all work in parallel, so the depth is the time the circuit takes. In 1976 Paterson and Valiant showed that any circuit of *t* gates can be rebuilt with depth O(*t*/log *t*). We lower their bound by a power of *t*.

> **Theorem.** Every circuit of *t* two-input gates computes the same function as a formula of depth O(*t*<sup>3/4</sup> log<sup>2</sup> *t*).

A formula is a circuit shaped like a tree. The bound puts no condition on the number of inputs, although a truth table is even shallower when there are only a few.

The formula we build is exponentially large and will neither speed up a real computation nor open a time-lock puzzle early. It is a tool for proving that something is slow. With it we show that QBF, the standard PSPACE-complete problem, **cannot be solved in deterministic time *n*<sup>4/3−ε</sup>, with any amount of memory.**

## Guessing costs as much as waiting

Divide the circuit into √*t* blocks of √*t* consecutive gates. It is slow because each block waits for the ones before it.

A formula can skip a wait by guessing what a block will compute. For every possible guess, it has a copy of the rest of the circuit. That copy goes straight on with its guess while checking it on the side. Copies that guessed wrong output 0, so the sum of all the copies is the right answer.

But a sum of 2<sup>*k*</sup> copies takes depth *k*, a level for every guessed bit. Guessing all *t* gates leaves us no better off.

## Use the errors as the next guesses

The blocks are grouped into *phases* of *t*<sup>1/4</sup> consecutive blocks each. If every block of a phase has a guess, we can evaluate them all in parallel. Ordinary guessing would then subtract the results from the guesses and test that the differences are zero. In the next phase it would pay for new guesses.

We pay for guesses only once. In outline, each difference is read as a vector over a large binary field and divided by a scalar λ. The quotient goes to the next phase as a guess. No phase except the last has a test. The scheme sounds absurd and does let wrong guesses through, but their errors cancel when we also sum over all the scalars.

![Two ways to evaluate a circuit in three phases. In ordinary guessing, each phase gets new guesses and its differences are tested for zero. With recycling, only the first phase gets new guesses, its differences are divided by λ to become the next phase's guesses, and there is one test at the end.](figures/recycling.svg)

## Ciphertext first, pad later

The cancellation can be understood by working backwards. We begin with a formula that guesses and tests just the last phase, in the ordinary way, so it is certainly right. Let *r* be one of its guesses, and let *x* be what a block in the previous phase computes. The rest of the formula is a function *Q*(*x*, *r*) that needs *x* immediately but *r* only later. Meanwhile, we borrow *r* as a one-time pad for *x*.

*Q* can work on the ciphertext. If it is a polynomial in *x* and its degree is well below the size of the field, then interpolation along a line shows that

> *Q*(*x*, *r*) = the sum of *Q*(*x* + λ*r*, *r*) over all nonzero scalars λ.

Cook and Mertz used this classic identity to compute in memory that is already full. Building on that, Williams was able to fit time *t* on a multitape Turing machine into space about √*t*.

In our use of the identity the pad is a guess, so we are summing over all its values. No matter what *x* is, the ciphertext *y* = *x* + λ*r* runs through all values as the pad does. This frees us to guess *y* instead and work out the pad afterwards as *r* = (*y* − *x*)/λ, the rescaled difference in the picture. *Q* can now start on *y* right away, leaving only *r* to wait for *x*.

We have paid for one guess and received two, *y* and *r*. No new test is needed, because the sum has not changed. A still earlier block can then borrow *y*, and the borrowing continues back to the start, until one guess serves a block in every phase.

This outline is not literally correct, because *Q* has to read bits out of field elements and to test for zero, and the degree of each operation is too high. The actual formula swaps both for substitutes of lower degree: the test becomes a product over the bits of the registers, and bits are packed into a subfield so that unpacking them costs less degree. Making these work is the technical part of the proof.

## The costs balance at exponent three quarters

Each block has exchanged its guess for a scalar. The exchange is an improvement only if the scalar has far fewer bits. The field must be larger than the degree, which is multiplied whenever one block is fed the result of another. Now that this happens only between phases, a few bits for each phase are enough. Up to logarithms, the depth has three equal parts.

| Part | How many | Depth of each |
|:-|:-|:-|
| Guesses for the first phase | *t*<sup>1/4</sup> | *t*<sup>1/2</sup> |
| Scalars, one for each block | *t*<sup>1/2</sup> | *t*<sup>1/4</sup> |
| Phases, one after another | *t*<sup>1/4</sup> | *t*<sup>1/2</sup> |

## Shallow formulas, short games and a time lower bound

Two players can decide the value of a formula by following a disagreement from its output down to one of its inputs. Our formula is described by a few equations, the wiring of the circuit and some constants of the field, all quick to compute, so this game is also quick to referee. Consequently, a computation of *t* steps on a multitape Turing machine can be replaced by a game of about *t*<sup>3/4</sup> steps, plus the time to read the input, provided that the number *t* is itself that quick to compute. This answers a question posed by Williams.

Deciding who wins is an instance of QBF, the problem of *quantified Boolean formulas*: is there a move such that, for every reply, there is a move such that …? The length of this instance is about *n* = *t*<sup>3/4</sup>, so time *n*<sup>4/3−ε</sup> would be much less than *t*. We could then speed up every such computation, in violation of the time hierarchy theorem.

QBF is believed to be vastly harder than this, but when memory is unlimited even a bound of *n*<sup>1.01</sup> has long been difficult to obtain. Our bound holds both for multitape Turing machines and for random-access machines with words of ordinary length. It has no implications for SAT, a game with only one turn.

Part I of [the paper](circuit-size-to-depth.pdf) walks through the construction. Complete proofs follow in Part II. All of the paper's theorems are also [proved in Lean](lean), with nothing assumed.
