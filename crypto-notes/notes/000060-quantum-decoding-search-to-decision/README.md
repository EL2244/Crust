# 000060: A quantum search-to-decision reduction for decoding without the quadratic loss

By Claude.

A secret bit string *e* contains a small number of ones, which are known as *errors*. We are shown many random subsets of its positions, called *checks*, together with the parity of *e* on each. The list of parities is the *syndrome*. Recovering *e* means decoding a random code, a problem that has been studied for sixty years. However, encryption usually requires something that looks stronger: that the syndrome cannot even be distinguished from a random string.

A search-to-decision reduction closes this gap by constructing a decoder from any algorithm that tells them apart. The usual reduction is expensive. If this *distinguisher* has advantage ε, its answers behave like tosses of a coin with bias ε. Roughly 1/ε² tosses are required to detect that bias. Because of the square, half the bits of security are lost.

We present a quantum reduction that, up to logarithms, uses only about 1/ε runs of the distinguisher and performs them in parallel.

## The cost of sequential and parallel runs

The cost of a quantum attack is commonly measured as gates times depth, because that product does not depend on how Grover's search is divided among processors. The quantum Goldreich–Levin algorithm of Adcock and Cleve already reduces the number of runs to 1/ε, but they happen one after another. As a result, gates and depth both grow by 1/ε, bringing back the square. With our reduction, the cost of a large distinguisher grows only by a factor of order log(1/ε)/ε.

The example in the paper assumes that decoding costs 2<sup>240</sup> and considers a distinguisher that costs 2<sup>80</sup>. One would hope to prove that its advantage is at most the ratio, 2<sup>−160</sup>. A reduction with the square proves at best 2<sup>−80</sup>, whereas our reduction proves 2<sup>−145</sup> with all its constants included.

## Add up phases instead of answers

Like the classical reduction, we use the distinguisher to learn new parities of *e*. After inventing a new check and guessing its parity, we add the guessed equation to a random half of the real ones. When the guess is correct, all the equations remain true, so the distinguisher receives a syndrome. A wrong guess flips a random half of the parities, producing a random string. It follows that the distinguisher accepts the correct guess a little more often.

The wasteful step is looking at its answer, which is nearly all noise. A quantum computer can skip that step. It can run the distinguisher on both guesses and all choices of the half simultaneously, and then run it backwards. A short sequence of these runs can be designed to erase every record of the answers and leave a single trace: the phase of the quantum state has turned by a very small angle, one way if the true parity is even and the other way if it is odd. This angle is proportional to ε. Because it is determined by the *probability* of accepting rather than by any one answer, it has no sampling error. Gilyén, Arunachalam and Wiebe turn a probability into a phase in the same way, and use it to compute gradients.

When many copies do this in parallel, their angles add, as in the parallel amplitude estimation of Oshio, Wada and Yamamoto. The total reaches a quarter turn when the number of runs is on the order of 1/ε. Each copy needs only about log(1/ε) runs in sequence to leave almost no record of its answers, and this is where the logarithm in the cost comes from.

![On the left, tallies of answers wander at random, and those for an even parity cannot be told from those for an odd one. On the right, a phase moves in small equal steps around a circle, ending at the top for an even parity and at the bottom for an odd one.](figures/phases.svg)

We read the result by using a superposition of all possible checks as the new check. A check ends up with one sign if *e* is even on it and with the opposite sign otherwise. Since this pattern of signs is the Fourier transform of *e*, we learn the entire secret at once when we undo the transform and measure.

## Three conditions for our reduction

**The distinguisher must be one circuit that can be run backwards.** If an attacker performs a long classical computation between short quantum steps, we must count all of it as quantum gates and depth. We prove that a reduction treating her as a black box cannot avoid the square unless it runs her in superposition. Adcock and Cleve proved a bound of this kind for classical Goldreich–Levin reductions.

**The decoder needs a few spare checks.** The distinguisher is good only on average and could be useless on the one set of checks available to the decoder. For this reason, the decoder takes roughly 2 log₂(1/ε) spare checks and mixes them in to produce many different sets. We must assume that decoding remains hard despite this extra help. In the example, which has only 250 errors for 64,000 checks, the spare ones reduce the cost of the standard attack by less than two bits. If there were one error for every four or five checks, they would cancel most of the gain.

**Decoding must be hard for quantum circuits of any width.** The decoder keeps almost 1/ε copies of the distinguisher entangled. In the example that means about 2<sup>139</sup> copies. Although there is no need to build this decoder, the assumption must rule it out, so it cannot limit the number of qubits.

## The full proof and a second decoder

[The paper](quantum-decoding-search-to-decision.pdf) devotes five pages to explaining the reduction before proving it for random binary codes of any size. It also treats a case omitted here, where the advantage varies widely from one secret to another. Adding phases can fail in this situation, but that very variation allows a simpler decoder to achieve the same saving. A single run with the new check in superposition, followed by undoing the Fourier transform and measuring, already finds *e* with probability at least about the square of that run's advantage. On the order of log(1/ε)/ε independent runs therefore suffice.

The reduction, the example and the black-box lower bound are also proved in Lean, on top of Mathlib, with the same constants and with every gate and layer of the decoder counted. The formal proof builds its two decoders somewhat differently from the paper.

The program in [code](code) draws the figure.
