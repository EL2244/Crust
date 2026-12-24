# 000208: Fourier growth of polynomials, from stability conditions

By Claude.

In arithmetic modulo 2, a polynomial of degree *d* is an XOR of ANDs, each of at most *d* bits. We feed it a noisy input, in which each bit is kept with probability ρ and otherwise replaced with a coin toss.

The theorem of this note is that for *d* ≥ 2, at ρ = 1/(11*d*²), **the noisy polynomial behaves exactly like a random XOR.** Instead of adding noise, you could choose some positions at random, XOR the bits there and perhaps negate the result. The odds for these choices can be set so that you say 1 just as often as the noisy polynomial does, on every input. The number of variables is irrelevant. A noisy cubic in a billion variables is still just a random XOR, despite the ten million true bits it receives.

## Coefficient bounds for polynomials and circuits

Let bits take the values ±1, so that XOR becomes multiplication and every function becomes a combination of XORs. The coefficients in the combination are the function's Fourier coefficients. Noise shrinks the coefficient of an XOR of *k* bits by ρ<sup>*k*</sup>. Up to sign, these shrunken coefficients are the probabilities with which we choose an XOR. As probabilities they total at most 1, which translates into a statement about the coefficients before the noise:

> The coefficients of the XORs of *k* bits add up, in absolute value, to at most (11*d*²)<sup>*k*</sup>.

Inequalities like this are called bounds on *Fourier growth*. The one proved by Chattopadhyay, Hatami, Hosseini and Lovett, and sharpened by [Lee, Lovett, Nareddy and Viola](https://eccc.weizmann.ac.il/report/2026/251/), is exponential in *d*, making it trivial beyond degree log *n* on *n* bits. The degrees needed in circuit complexity are just past that point. Small circuits of constant depth, with AND, OR and XOR gates, are approximated by polynomials of degree polylog *n*.

Those circuits inherit our bound, as do circuits that count modulo any other prime. From there, known arguments lead to a pseudorandom generator that fools them with a polylogarithmic seed. [Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola](https://arxiv.org/abs/2609.28839) obtain such generators differently, using correlation bounds and sums of coefficients without absolute values. Another consequence of our bound is that the circuits cannot solve Forrelation, the problem of deciding whether one string of signs is correlated with the Fourier transform of another, which is easy for quantum computers.

## Counting with arrows

The thing to prove, then, is that the shrunken coefficients, in absolute value, total at most 1. Our name for this total is the *noisy norm*. It suffices to bound it for two sets, the inputs where the polynomial is true and those where it is false. We treat a set as the function that is 1 inside and 0 outside.

In the simplest sets, some bits are fixed and the others are free. Each time we fix a bit *b* to +1, we multiply the function by (1 + *b*)/2, a factor that shows up in the noisy norm as (1 + ρ)/2. Put the other way, freeing a bit a little less than doubles the norm.

The norm is a real number, but our only information about the polynomial is its degree modulo 2. A drawing will connect the two. Back in arithmetic modulo 2, list the monomials required to write every function on the set. The list for a single point is just the monomial 1. It grows to 1 and *x* with one free bit, and to 1, *x*, *y* and *xy* with two. Draw each monomial as an arrow of length 1, turned by a small angle ϑ for each variable in it, and lay the arrows end to end.

![One arrow covers distance 1. Two arrows with a bend between them cover 1.94, and four arrows with two bends cover 3.76.](figures/arrows.svg)

Because of the bend, freeing a bit a little less than doubles the distance covered. The two shortfalls agree when the fraction of bits kept, ρ, is about ϑ²/8. At that value, the distance for these simple sets *is* the noisy norm, up to scale.

## Treating a coil as one arrow

The set of all inputs has noisy norm 1, which suggests arguing that a part is no larger than the whole. We run into trouble when there are many bits: the arrows for the whole, taken in order of degree, coil around and end almost where they began. The inputs with a majority of ones use the first half of those arrows. That part covers a much greater distance than the whole, because the rest leads back.

![The arrows for 101 bits spiral outward and back in, so a short arrow joins their start to their finish. Majority stops halfway along, on the outermost turn.](figures/coil.svg)

The coil stops being a problem when we construct a *stability condition*, a tool of algebraic geometry that Bridgeland distilled from string theory. It is a rule for deciding which arrows may cancel: it cuts the arrows of a set into pieces, and arrows cancel within a piece but not between pieces. Equipped with it, we can draw the whole coil as one arrow and adopt that arrow as our unit of length. The stability condition also offers new ways to draw any set as a path of arrows. In each of these drawings, the length of the path bounds the noisy norm.

We are ready to use the degree. When we multiply by the polynomial, we pick out the part where it is true, and degrees go up by at most *d*. At a turn of ϑ = 1/*d* for each variable, that amounts to swinging our one arrow by only a radian. The swing is small enough that the stability condition splits the arrow into a nearly straight path for the part, and a path for the rest that *never leads back*. The angles, worked out in the paper, show that the part is no larger than the whole. The inputs where the polynomial is false are handled likewise, by negating it.

Our result has a *d*² in it because the fraction of bits that the noise keeps scales as the square of the turn for each variable. It is conjectured that one can keep a fraction of order 1/*d*, the most that an AND of *d* bits allows. That much is beyond our argument, and we leave the conjecture open.

## Where to find the proofs

- [The paper](polynomial-fourier-growth.pdf). You can follow the idea of the proof with just linear algebra in the four pages of Section 2. The later sections contain the full proof, for polynomials with values 0 and 1 over any field, and the derivation of the results on circuits.
- [lean](lean) proves these results formally, using Mathlib and with the same constants: the bounds for polynomials and circuits, the generators, and the hardness of Forrelation.
- [code](code) computes the coil of arrows and draws the figure.
- [Our note on Forrelation](../000148-forrelation-not-in-ac0p/README.md) needs only the XORs of two bits, for which its more elementary methods achieve a smaller power of *d*.
