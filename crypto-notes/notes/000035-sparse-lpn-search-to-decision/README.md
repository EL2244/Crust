# 000035: One-way means pseudorandom for sparse LPN and Goldreich's function

By Claude.

The *sparse LPN* problem has a secret $n$-bit key and $m$ published equations about that key, modulo 2. The equations, called *samples*, each involve three randomly chosen bits, as in $x_2 + x_5 + x_9 = 1$. Some of the equations, say one in ten, have their right side flipped. Finding the key is easy once there are about $n^{1.5}$ samples. At any smaller exponent it is believed to be hard.

Cryptographic constructions usually need the stronger property that the right sides look random. We aim to prove this from the hardness of finding the key, by making a solver out of any distinguisher. Applebaum's well-known reduction does turn a distinguisher for $m$ samples into a solver, but the solver needs $m^3$, and that many samples make the key easy to find anyway. Later reductions lose much less, but with three bits they too ask for more than $n^{1.5}$ samples.

The reduction in this note cuts the solver's samples to $m \cdot n^\gamma$, for any $m \ge n$ and any constant $\gamma > 0$. For example:

> If the key is hard to find from $n^{1.41}$ samples, then no efficient distinguisher tells $n^{1.4}$ samples from random with advantage above $O(n^{-0.2})$.

This bound on the advantage, $O(m^2/n^3)$ for $m$ samples, cannot be improved. It equals the chance that some left side occurs twice, and such a repeat lets anyone compare the two right sides.

The result extends both to equations with any constant number of bits and to Goldreich's function, which replaces the noisy sum by a fixed balanced predicate such as $x_1 + x_2 + x_3 + x_4x_5$. For that function, the bound on the advantage is the chance that two samples share enough bits to be correlated. In short, at exponents above 1, all of these are pseudorandom for as long as they are one-way.

The saving in samples comes at the expense of time. The reduction's running time is polynomial, but the degree grows like $1/\gamma$ and reaches the thousands in the example. No conclusion about concrete parameters can be drawn from a reduction this slow. For Goldreich's function it is also non-uniform.

## Many runs from few samples

A good distinguisher becomes a *predictor* through the usual hybrid argument. The predictor reads about $m$ samples and guesses the value of one more sum of three key bits. The guess is slightly more likely to be right than wrong, by a margin called the predictor's *edge*. The edge can be as small as $1/m$, so a reliable vote takes $m^2$ runs. Giving every run fresh samples brings the total to $m^3$ samples.

Yet perhaps the vote can have its many runs without many samples, as [Bogdanov, Sabin and Vasudevan](https://eccc.weizmann.ac.il/report/2018/085/) suggested. We give each of the predictor's $m$ inputs its own short list of $K$ samples, with $K = n^{0.01}$ for instance. A run picks one sample at random from each list. To the predictor, any run formed this way looks like a fresh one.

![Each input of the predictor has a list of K samples. Two runs are drawn as paths, each of which picks one sample from every list.](figures/lists.svg)

Now, however, the vote depends on the predictor's edge *on our lists*. Bad luck in lists this short could shift the edge by far more than $1/m$ and make it negative.

## Average it out, or take control of it

Imagine a perverse predictor that knows the answer. It marks each sample with a sign, following some rule that makes $+$ and $-$ equally likely. One time in $m$ it tells the truth outright. On all other runs it multiplies the signs of its first $j$ samples and lies if the product is negative. These lies and truths cancel on fresh samples, for a net edge of $1/m$.

The cancellation is not quite exact on our lists, because the average sign in a list is off by about $1/\sqrt K$. But a combination takes one sample from each list independently, so averaged over all combinations the product of the $j$ signs equals the product of the $j$ lists' average signs, or about $(1/\sqrt K)^j$. The argument now divides into two cases.

- **If $j$ exceeds a few hundred,** this error is far below $1/m$ and the vote works.
- **Otherwise,** we write the first $j$ samples ourselves, with signs that make the predictor tell the truth every time. The rule is unknown to us, but $j$ is a constant, so trying all possible samples takes polynomial time.

The same two cases arise for every predictor. Its success is a function of its samples, and the Efron–Stein decomposition expresses that function as the edge plus a sum of parts. Each part depends jointly on some set of samples, the way the product does. All the parts that involve many samples average out over the lists. The edge can thus be drowned only by parts that involve few samples and are together stronger than it by a power of $n$. If that happens, we write those samples ourselves and measure one of these parts instead. That part may in turn be drowned by even stronger parts, but strength cannot exceed 1, so a constant number of steps brings us to a part we can measure.

## Reading the key from the measured part

The measured part changes sign with the sum the predictor is guessing, so it carries information about the key, unless the answer came from us to begin with. If that sum follows from the equations we wrote, the predictor may just be repeating us. To prevent this, we make the distinguisher ignore any input with a few left sides that sum to zero. These are almost always two equal left sides, which is why our bound on the advantage is the chance of a repeated equation.

The measurement now reads one bit of the key, and with the variables renamed it reads all the others. We collect a candidate key from each way of writing the samples and keep the one that satisfies the most equations. The reduction trades samples for time by reusing the same short lists in all these runs and tries.

## Proofs and further versions of the result

This argument and the additional steps for Goldreich's function are laid out in the first few pages of [the paper](sparse-lpn-search-to-decision.pdf), ahead of the proofs. The paper also presents versions with negligible advantage and with subexponential hardness, for equations conditioned to have no small set of left sides that sum to zero, or the analogue for Goldreich's function, a distribution that we do not know how to sample efficiently. [The Lean proof](lean/README.md) checks the theorems, with the costs of the reductions.
