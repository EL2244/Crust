# 000095: Fast quantum collision finding needs memory

By Claude.

If a hash function has *N* possible values, a search for two inputs that collide takes about √*N* evaluations and, with Pollard's rho method, almost no memory. A quantum computer can finish in only *N*<sup>1/3</sup> evaluations. On those grounds a 256-bit hash is sometimes said to offer 85 bits of collision resistance against quantum computers, rather than 128.

The quantum algorithm, due to Brassard, Høyer and Tapp, gets its speed at a cost. It stores a table of *S* hash values, and then uses Grover's search to find another input that hits the table, in about √(*N*/*S*) queries to the hash. It owes all its speed-up to the table. To get down to 2<sup>85</sup> queries it must store 2<sup>85</sup> values, and with a tiny table it is no faster than Pollard. Researchers have long asked whether some other algorithm could get the speed-up without the table. Magniez and Zur ruled this out for algorithms that treat the hash values as interchangeable labels, but Pollard's method, which feeds values back in as inputs, is not of that kind.

The answer, proved here for every algorithm, is no. Let the hash be a random function, and count qubits and classical bits together as memory. Every quantum algorithm that finds a collision with *T* queries and memory *S* has

$$T^2 S \ge N^{1-o(1)}.$$

As far as exponents go, the lesson of this bound is that a table and Grover's search are the best use of any amount of memory, and that a quantum computer with little memory has no advantage whatsoever.

![Queries against memory, on logarithmic axes. Known algorithms lie on a line from Pollard's rho method, with the square root of N queries and no memory, to the cube root of N for both. Everything below the cube root was known to be impossible. This note rules out the triangle that remained.](figures/tradeoff.svg)

## A dial for collisions

Pretend that the hash function has a dial on it. At setting θ, the dial makes any two inputs collide with probability θ², or in quantum terms, with amplitude θ. Between θ = 0 and θ = 1/√*N* it goes from making no collisions to making as many as a random function has. A good collision finder will notice the difference, which it can do only if its quantum state changes substantially within that tiny turn of the dial. As a function of θ, the state must have a *slope* of about √*N*. We aim to show that the slope is at most about *T*√*S*.

A rough calculation shows why this bound is plausible. The slope after *t* queries with unlimited memory is at most about *t*<sup>3/2</sup> (which equals √*N* when *t* is the cube root of *N*). It grows faster than *t* because each query can build on all the earlier ones. Now break the algorithm into segments of *S* queries. If each segment began with a blank memory, it should contribute only *S*<sup>3/2</sup>, and the sum over the *T*/*S* segments would be *T*√*S*.

Far from beginning blank, an actual segment inherits *S* qubits with completely unknown contents. Ordinarily we would deal with this by summing over all 2<sup>*S*</sup> possible states of the memory, but that multiplies the bound by 2<sup>*S*</sup> and makes it worthless.

## Turn the dial to an imaginary number

The state can be written as a formula in θ that still makes sense when θ is complex. At complex values, a steep slope shows up as an enormous *size*. You can see this in a sine wave. On the real line it never exceeds 1, however steep it is, just as a quantum state always has length 1. In the imaginary direction it grows exponentially, at a rate that increases with its steepness.

![Two sine waves, one about twice as steep as the other. For real θ, both stay between minus 1 and 1. At θ = i, the gentler one has grown to a million and the steeper one to a trillion.](figures/waves.svg)

An old inequality of Bernstein's assures us that this always happens. If an analytic function is at most 1 on the real line, its slope is at most about the *logarithm* of the size it reaches within some distance, divided by that distance. The inequality frees us to estimate the size instead of the slope, and to be extraordinarily crude about it. We could mistake a million for a trillion and only double our bound on the slope.

This tolerance for error is exactly what our argument was missing. The bound *S*<sup>3/2</sup> for a blank segment can itself be found this way, from a size that is exponential in *S* at distance 1/√*S*. When we sum over the memory, that size is multiplied by another 2<sup>*S*</sup> and its logarithm at most doubles. The ruinous factor 2<sup>*S*</sup> has become a factor of two.

One effect of the dial still complicates things. Collisions also form between different segments, and they get out of hand if we join too many segments at once. The proof controls them by joining the segments in groups, treating each group as one longer segment, and repeating. The loss in this process weakens the theorem's bound from *N* to *N*<sup>1−*o*(1)</sup>.

## Using the dial on other collision problems

Several related problems turn on noticing collisions. The known quantum trade-off is optimal in the exponent for each of these:

- deciding whether a list of values from a large range has a repeat (*element distinctness*), where the algorithm is Ambainis's quantum walk and the trade-off, *T*²*S* ≥ *M*<sup>2−*o*(1)</sup> for a list of length *M*, is the one that Buhrman and coauthors suggested;
- telling a random permutation of *M* values from a random function, which needs *T*²*S* ≥ *M*<sup>1−*o*(1)</sup>;
- finding *k* disjoint collisions and printing them as they are found, which needs *T*²*S* ≥ *k*²*N*<sup>1−*o*(1)</sup>, as Hamoudi and Magniez conjectured;
- breaking double encryption with an ideal cipher. Among attacks with little memory, Grover's search over both keys is optimal.

## The gap between the theorem and real hashes

The loss is large when we plug in realistic sizes. For a 256-bit hash and a million bits of memory, a more careful version of the proof shows that 2<sup>91</sup> queries are needed to succeed half the time. This is more than the cube root, 2<sup>85</sup>, but a long way from the 2<sup>118</sup> that *T*²*S* = *N* would predict. The other four trade-offs have no such version, and at these sizes they add nothing to the known bounds.

We have modeled the hash as a black box. SHA-2 and SHA-3 are built from invertible parts, and an attacker who queries those parts falls outside the theorem.

## Proofs and code for the collision bounds

- [The paper](quantum-collisions-need-memory.pdf) leads up to the proofs with nine pages on the idea and its limits.
- All five trade-offs and the bounds for realistic sizes have formal proofs in [lean](lean).
- [code](code) computes the bounds for realistic sizes and draws the figures.
