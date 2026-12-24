# 000101: Quantum and precomputation speed-ups for hash collisions do not multiply

By Claude.

In a Merkle–Damgård hash, successive blocks of a message are mixed into a *chaining value*. We take the number of chaining values to be *N* and model the mixing by a random function. An attacker gets a random starting value, known as the *salt*, and has *T* queries to the function in which to find two colliding messages of up to *T* blocks. The birthday attack succeeds with probability about *T*²/*N*.

Either of two resources will raise that probability. A quantum computer multiplies it by about *T*. Alternatively, before seeing the salt, the attacker can study the function for any length of time and keep *S* bits of *advice*. The advice multiplies the probability by about *S*. What if the attacker has both?

| Gain over the birthday attack | Classical computer | Quantum computer |
|:-|:-:|:-:|
| No advice | 1 | *T* |
| Advice of size *S* | *S* | ***S* + *T*** |

A bound of Guo, Li, Liu and Zhang is consistent with the gains multiplying, to *ST*. We prove that they only add, up to a factor *N*<sup>*o*(1)</sup>, even if the advice is a quantum state of *S* qubits. For messages of two blocks, [Agrawal, Ghoshal and Koppula](https://eprint.iacr.org/2026/2694) prove the same bound with only logarithmic losses; our result covers messages of up to *T* blocks. When *S* = *T*, for example, either resource without the other lowers the cost of a collision from *N*<sup>1/2</sup> queries to *N*<sup>1/3</sup>. The combination might have lowered it to *N*<sup>1/4</sup>, but in fact it stays at *N*<sup>1/3</sup>.

## Two ways to fill one table

The quantum attack devotes some of its queries to filling a table with about *T* hash values. Its next step is to find another block that hits one of these targets. This is done with Grover's search, which can sift *T*² candidates in *T* queries. The attack gains a factor equal to the size of the table.

A quantum attacker with advice has another way to fill the table. It picks about *S* chaining values ahead of time and, for each, computes two blocks that collide from there. When the salt arrives, it searches for a first block leading to one of these targets and finishes with the stored pair. This known attack enlarges the table to *S* + *T* entries and thereby matches our bound, with two-block messages and classical advice.

A classical attacker, limited to trying *T* candidates rather than *T*², offsets the difference with *T* times as many targets. Each stored pair goes at the end of a chain of *T* blocks, so that a hit anywhere on a chain means success. The gains would multiply if Grover's search could be aimed at all these *ST* targets. The search, though, depends on recognizing a target when it hits one, and only the ends of the chains are stored. The work of following each candidate along the chain cancels out the benefit of the extra targets.

All this suggests that the quantum attacker is limited by how many targets it can *hold*. Our proof shows that every attack is subject to that limit.

## Many runs fit in little memory

In proofs it is standard to guess the advice. The probability of guessing right, 2<sup>−*S*</sup>, sounds hopelessly small. But if we run the attacker on *S* different salts with the same guess, each run's share of that loss is only a factor of two. Together the runs form an algorithm that has no advice and tries to find *S* collisions in *ST* queries. We now need a bound on how likely it is to find them all.

Earlier proofs for long messages treated this algorithm as if it remembered everything it had seen. They ended up with the gain *ST* because its later runs would then have a table of *ST* values. In reality, the runs pass only the advice to one another. What is more, *T* queries can bring only about *T* qubits of information into the attacker's computer, however large it is. The whole algorithm therefore fits in memory of about *S* + *T* if we clear the workspace after each salt.

![Memory in use over S runs of T queries each. If everything is remembered, it climbs steadily to ST. In fact only the advice is kept from run to run, so it rises and falls like the teeth of a saw, and never exceeds S plus T.](figures/memory.svg)

At the same time, [fast quantum collision finding needs memory](../000095-quantum-collisions-need-memory/README.md). The linked note shows that it is essentially optimal for an algorithm to fill its memory with a table and run Grover's search. We should expect memory *S* + *T* to bring a gain of *S* + *T*.

## Collisions that overlap or get erased

Two obstacles keep us from applying that note's theorem directly. One is that the collisions it counts are disjoint, while our runs may share collisions, for instance by finishing with the same stored pair. The other obstacle is quantum advice, which cannot be copied and so has to be passed from each run to the next. In the known way of passing it on, we run the attacker, check its answer, and then run it backward, keeping the branch in which its workspace ends up blank. The collision is erased in the process, and the algorithm has no output.

Still, there cannot be *S* successes without *S* coincidences between values. For two runs to share a stored pair, their paths have to merge on the way to it. With this in mind, we imagine varying the rate of coincidences and expand the amplitude of success as a power series in that rate. All terms below the *S*-th power vanish. The method of the memory note shows that, for an algorithm with so little memory, the amplitude stays below 4<sup>*S*</sup> at rates up to about 1/((*S* + *T*)*T*²), and this bounds the coefficients of the rest. The theorem follows when we substitute the true rate, 1/*N*.

## Short messages and real hashes

When we say that the gains only add, we are allowing long messages, of about *T* blocks. A limit of two blocks does not hinder the quantum attacker, whose messages are that short to begin with. The classical attacker, on the other hand, cannot fit chains within the limit, so advice on its own gains much less and helps only when *S* exceeds *T*. This smaller gain *does* multiply with the quantum one, since advice provides more targets and Grover's search provides more tries at them. Agrawal, Ghoshal and Koppula conjecture that messages of *B* ≤ *T* blocks make advice about *B* times more useful to a quantum attacker, as they do for a classical one. Our bound rules this out once *B* is at least a fixed power of *N* and *T* is well below *N*<sup>1/3</sup>: the length does not change the exponent.

The theorem identifies the right exponent, but the factor *N*<sup>*o*(1)</sup> is so large that we improve on the old bound only for hash values thousands of bits long. At 256 bits we learn nothing new. The theorem also does not apply to SHA-2 or SHA-3, which are built from parts an attacker can run backward as well as forward.

The proof is in [the paper](quantum-advice-collision-bound.pdf), after six pages that explain the attacks and the idea. In [lean](lean), the theorem is proved formally, and so is the rest of the table above, up to factors *N*<sup>*o*(1)</sup>.
