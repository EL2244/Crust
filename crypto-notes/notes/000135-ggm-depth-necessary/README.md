# 000135: The depth of GGM is necessary for black-box pseudorandom functions

By Claude.

Goldreich, Goldwasser and Micali (GGM) construct a pseudorandom function out of a generator that doubles the length of its seed. The key sits at the root of a binary tree, the generator expands each node into its two children, and the input chooses a leaf. No call on the way down can start before the previous one has finished. If the input is first hashed to a shorter one, the depth for an *n*-bit key can be anything that grows faster than log *n*. Nothing shallower has been found since the 1980s.

**No fully black-box construction gets by with O(log *n*) rounds of calls.** We prove this in a model that allows polynomially many parallel calls in a round and any computation between rounds. *Fully black-box* means that the construction uses the generator only by calling it, and that the security proof is a polynomial-time reduction which only calls the generator and the adversary.

A simple law explains the bound: **in *r* = O(log *n*) rounds, the largest factor by which such a construction can stretch its seed is about 2<sup>*r*</sup>.** The leaves of GGM's tree already achieve that. A pseudorandom function can be evaluated at many inputs in parallel to stretch its key by any polynomial factor. The law forbids this as long as 2<sup>*r*</sup> is bounded by a polynomial.

This note proves both the law and the bound, for constructions that may call the generator at many lengths. The proof was found independently of two papers on the same questions, and we are glad to point to them. [Alon, Dinur and Venkitasubramaniam](https://eprint.iacr.org/2026/2803) prove the bound on rounds, with an adversary of the same kind as the one below, and also bound the total number of calls. [Korten](https://eprint.iacr.org/2026/2728) proves both the law and the bound, with sharper numbers when the generator is called at one fixed length.

![Three rounds of GGM's tree turn n bits into 8n with seven calls. Three rounds with polynomially many calls, and any computation between them, have no black-box proof beyond about 8n.](figures/rounds.svg)

## Wanted: a useless adversary

A reduction is given a string as its *challenge* and asked whether the string is an output of the generator *f*. It must be able to tell for every *f*, with the help of any adversary that breaks the construction, however slow. The choice of *f* and of the adversary is thus left to us. We make *f* a random function, let the adversary read all of it, and look for an adversary that breaks the construction without helping the reduction.

The naive candidate tries every seed and accepts exactly the true outputs of the construction. But a reduction may be able to insert its challenge into a run of the construction as one of *f*'s answers. If this adversary accepts the result, the challenge was real. We need something less exact.

## Let the answers be lies

We design our adversary to be more gullible. Given a string, it lists every *explanation*: a seed and a run of the construction ending in that string, where any of *f*'s answers may be lies. A truthful explanation has weight 1, and each lie multiplies the weight by a tiny penalty. The adversary totals the weights and accepts with that probability, or always if the total reaches 1. Every true output gets enough weight to be accepted for certain.

The penalty is a little milder than the chance of guessing a seed of *f*. To put numbers on this, let *f* map 1000 bits to 2000, and let the penalty be a billion divided by 2<sup>1000</sup>. The simplest construction we can try just outputs *f*(seed). Any string then has 2<sup>1000</sup> explanations (pick any seed and lie about the answer), whose total weight is a billion. A real output has the truthful explanation on top of all those, for a weight of a billion and one. Among so many lies, the truth does not stand out.

No other construction leaves a reduction any better off. If its challenge is real, then one lie has come true, but at a random seed unknown to the reduction. On average, the share of the weight involving that seed is so small that lifting one penalty makes no difference. The proof replaces the billion with a number larger than any polynomial.

## One lie makes up for two

We have yet to see this adversary reject anything. In the example, the free choice of a 1000-bit seed made up for the penalty on one lie. But a lie is another free choice, of a 2000-bit answer, and is long enough to make up for two lies in the next round. Those can make up for four in the round after, and the pattern continues until the lies of the last round dictate the output.

The power of lies ends there. In each round, the sum over the ways to lie about a set of calls is capped at 1 before their penalties are applied, so that lies make up only for later lies, never for themselves. A true output still scores 1, since its truthful explanation alone reaches the cap. With the caps in place, the free choice can at most double from round to round, even if there are polynomially many calls to lie about. By the end, a seed of *n* bits accounts for about 2<sup>*r*</sup>*n* bits of output. If the output is much longer than that, a random string gets almost no weight and is rejected, so the adversary breaks the construction.

## Stronger and weaker generators

No polynomial stretch is large enough for a generator to give a fully black-box pseudorandom function in a constant number of rounds. A wider version of GGM's tree shows that this bound is tight: a generator from *n* bits to *n*<sup>2</sup> can give each node *n* children, and the tree may then have any depth that grows without bound. At the other end, if the generator adds a single bit, a lie makes up for barely more than one lie, and *n*<sup>o(1)</sup> rounds are too few even to double the seed. This is equally true of a one-way function, since a generator that adds a single bit is itself one.

Our proof does not apply to one-way permutations, or to reductions that make quantum queries or get advice about *f* or the adversary. Korten's proof allows such advice, and it gives sharper numbers when the generator is called at one fixed length. The bounds are also compatible with shallow functions from stronger or more specific assumptions, such as [one from LPN](../000097-shallow-prf-from-lpn/README.md) that has logarithmic depth.

Two papers on restricted cases led the way. [Beimel, Malkin and Mazor](https://eprint.iacr.org/2024/1104) proved a logarithmic bound for tree-shaped constructions. [Alon, Dinur and Venkitasubramaniam](https://eprint.iacr.org/2026/1192) ruled out one round of few calls for a natural class of reductions, with an adversary that already invents some of the generator's answers.

[The paper](ggm-depth-necessary.pdf) combines a longer discussion of the idea with about three pages of proofs. The theorems have [proofs in Lean](lean/README.md) as well, and so does the security of GGM's construction.
