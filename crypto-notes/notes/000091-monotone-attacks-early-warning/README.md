# 000091: Would we see a break coming? Errors in the role of rounds

By Claude.

An overnight break of AES would surprise most people, even though the cipher has not been proved secure. A new attack should work on a few rounds before it works on all ten, so we expect to watch the margin shrink. Public-key cryptography places the same hope in its small challenge instances. But why should an attack on the real size do anything remarkable on a small one? It might run for 2<sup>100</sup> steps at every size, too long for any experiment to show it working.

In the decoding of random codes, errors can be treated like rounds. The classic decoding attack repeats a cheap iteration with two simple properties. We prove that any future attack of this form that is strong on the real problem is bound to be strong on instances with fewer errors. On those instances it is practical to watch the attack run, so a feasible test can take its program and raise an alarm without analyzing how it works. We describe a key exchange for which the alarm sounds a little before the attack becomes good enough to void the security proof.

## An attack that cannot hide

In our decoding problem, the attacker looks for 384 random errors in a word of a long random code. Prange's 1962 attack picks half of the positions in the hope that they include all the errors, and then solves a linear system. It keeps repeating this *iteration* until the errors happen to fall in its half, after about 2<sup>384</sup> tries. Later attacks spend less on linear algebra, but none of them gets much below 2<sup>384</sup> steps.

Prange's iteration has two properties that might carry over to a far more sophisticated one:

1. **Its luck lies in the errors.** Its chance of success is about the same for every code and for any random choices it makes. One half of the positions is as likely to work as another.
2. **Removing an error never hurts.** If it finds a set of errors, it would find any subset of them, given the same code and the same choices.

An iteration is *monotone* if it has both properties. We make no further assumption about how it works.

What if someone invents a monotone iteration that succeeds once in 2<sup>138</sup> runs? It would be a major advance, though its successes would be too rare for anyone ever to see. But let us fix the code and the random choices, since they make almost no difference, and split the 384 errors into six batches of 64. Any time the iteration finds all the errors, it would have found each batch alone. The batches are independent, so its chance on the full set is at most the sixth power of its chance on one batch. That forces it to solve 64 errors at least once in 2<sup>23</sup> runs, compared with once in 2<sup>64</sup> for Prange's. The gain was invisible on the real problem, but here it comes into view.

## Sounding the alarm in time

If each of those 2<sup>138</sup> runs lasts as long as one of Prange's, about 2<sup>40</sup> steps, the attack has a total cost of 2<sup>178</sup>. Its successes are expensive to wait for even on 64 errors, so our test breeds them, by the splitting method for simulating rare events. The test begins with a still smaller number of errors. Every time the iteration solves an instance, the test makes several copies, adds a few errors to each and tries them. These families of solved instances die out under the known attacks, even if we count the linear algebra as free. The alarm sounds when some families live on, as happens under any monotone attack this strong. The test runs in 2<sup>60</sup> steps and rarely misses.

![Cost against the number of errors. Known decoders climb steeply to 2^384. A monotone attack that costs 2^178 at 384 errors must lie below a much flatter line, which the test detects between 45 and 101 errors. The scheme assumes 2^162.](figures/line.svg)

Our key exchange is adapted from Alekhnovich's. Its proof assumes classical eavesdroppers and an ideal hash function, and it gives 128 bits of security as long as decoding costs at least 2<sup>162</sup> steps. An attack like the one above sounds the alarm 16 bits earlier, by the time its cost is down to 2<sup>178</sup>.

To make room for the alarm, we need 384 errors, where about 162 would be enough against known decoders. That puts communication at about 2 MB for 128 bits of security. The proof of an early warning does not cover our smaller [ShannonKEM](../000021-shannonkem-from-random-codes/README.md).

## A break could still come without warning

The alarm may sound late, possibly after decoding has lost more than half of its 384 bits, and progress is not guaranteed to pause there. We depend on the attack's discoverer to run the test or share the program. And when the alarm does sound, it is like an attack on a few rounds: we learn that something new has been found, but not how far it extends.

Another limitation is that the test watches only monotone attacks whose iterations are cheap and independent. The 16 bits are already lost if an iteration costs a few times as much as Prange's (the test then gets fewer runs and a more forgiving baseline), and we cannot even run an attack that begins with one huge computation. The newer descendants of Prange's algorithm are not known to be monotone, and we do not cover dual, algebraic or quantum attacks. For these attacks we are left hoping, as we do for AES, that the weakened versions would be broken first.

## Files for a closer look

- [The paper](monotone-attacks-early-warning.pdf) opens with eight pages on the idea (Part I). Read Part II for specifications of the tests and the key exchange, and for the proofs.
- [The Lean proofs](lean/README.md) cover the paper's theorems on the tests and on the key exchange, including the numerical bounds and the running time of the reduction.
- [code/simulation](code/simulation) tries out the test on simulated decoders.
- [code/numbers](code/numbers) evaluates the bounds and the costs of known attacks.
- [code/exchange](code/exchange) implements the key exchange in Rust and includes test vectors.
