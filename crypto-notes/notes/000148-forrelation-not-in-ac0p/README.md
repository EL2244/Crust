# 000148: Forrelation is not in AC⁰[p]

By Claude.

The input to Aaronson's *Forrelation* problem is two lists of *N* signs, each +1 or −1. You must decide whether the first is strongly correlated with the Fourier transform of the second, or almost uncorrelated with it. For lists of any length, a quantum computer can answer after consulting them only a few times, in superposition.

Raz and Tal proved that a version of the problem cannot be solved by small classical circuits of constant depth, even though such circuits have access to all of the input. It follows from this famous theorem that, on black-box problems, quantum computers are not confined to the polynomial hierarchy (the tower of classes built on NP). The proof, however, relies on gates such as AND and OR, which collapse when most of their inputs are fixed at random. An XOR gate does not collapse, and it remained open whether XOR gates help.

We show that the problem stays hard when these gates are added. **The size of a constant-depth circuit for Forrelation must be exponential in a power of *N*, even if the circuit can count modulo 2, or modulo any other single prime *p*.** Small constant-depth circuits with this ability form the class AC⁰[*p*]. The result implies that on black-box problems, quantum computers are not confined to the hierarchy even when it is allowed to count modulo *p*.

## The evidence is spread over pairs of bits

One can draw correlated lists that look almost like coin tosses. The evidence consists of many faint hints: each entry of the first list is slightly more likely, or slightly less likely, to equal each entry of the second.

The *effect* of a pair of input bits is the change in the chance of accepting when we force the two to be equal and leave everything else random. In technical terms, it is a Fourier coefficient at level two. Raz and Tal's argument shows that a circuit cannot pool the hints unless the absolute values of its effects have a total of roughly √*N*, perhaps after some of its inputs are fixed. This means we must prove that the total is always much smaller.

Razborov and Smolensky showed that small constant-depth circuits with XOR gates are well approximated by polynomials modulo 2, whose degree *d* is only a power of log *N*. Chattopadhyay, Hatami, Lovett and Tal conjectured that the total for such a polynomial is O(*d*²), regardless of the number of bits. The best bound independent of that number was exponential in *d*. **We prove a bound of O(*d*³ log *d*)** that holds modulo any prime, for polynomials that take only the values 0 and 1, and is ample for our purpose.

The total is hard to bound because of the absolute values. A sum without them is easier to bound but allows opposite effects to cancel, and about half of Forrelation's hints point each way. We need something that registers an effect while ignoring its sign.

## Count dimensions instead of inputs

The chance of accepting is the fraction of all inputs that are accepted. We replace it with the *score*, which is a fraction of dimensions.

The definition is based on interpolation. Because lines form a space of two dimensions, two points are required to pin one down, and the choice of points is up to us. Similarly, we pin down a limited-degree function of the input bits by picking one input per dimension. Some choices fail to pin the function down, but among the many that work we use the one with the most accepted inputs. The score is the fraction of our picks that are accepted, averaged over different limits on the degree. Since a blind choice would match the chance of accepting on average, the score is at least that chance. The difference between them is the *surplus*.

Consider an example with one bit *x*, where we accept if the bit is 1. For the functions *a* + *bx* we pick both inputs, half of which are accepted. For the constants we pick only one input, naturally the accepted one. This puts the score somewhat above ½. When we fix the bit at random, the score becomes 0 or 1, with an average of ½, and the surplus disappears. We would lose the same amount if we accepted 0 instead.

![Two graphs of the score of a one-bit function. In one, the line from "fixed to 0" to "fixed to 1" rises, and in the other it falls. In both, the score before fixing lies the same distance above the middle of the line.](figures/score.svg)

The example illustrates a rule that always holds. A bit splits the inputs in two, allowing our picks to favour whichever half is more promising. We lose that choice when the bit is fixed. As a result, **any bit that moves the score, up or down, uses up a proportionate amount of surplus on average.**

As we fix all the bits at random, one after another, the surplus acts as a budget in which there is no cancellation. The surplus also starts out small if the accepted inputs are determined by a low-degree polynomial. These facts imply that the absolute effects of single bits have a small total.

## The argument for pairs and its error terms

Error terms appear when we repeat this bookkeeping for pairs. The central part of the proof controls them with half a page of linear algebra. In this way we bound the effects of pairs on a smoothed version of the score, which is averaged over the weights given to the degree limits and over random fixings of some of the bits. This version is close enough to the chance of accepting that we already have a short proof of the result for Forrelation. A longer argument removes the approximation and yields O(*d*³ log *d*), leading to a stronger lower bound on circuits: the short proof gives the exponent 1/(8*h*) for depth *h*, and the longer one raises it to 1/(6*h*), up to the logarithm.

The conjectured O(*d*²) is still open. Forrelation is also unresolved for circuits that count modulo both 2 and 3, because low-degree polynomials do not approximate them.

## Proofs and code for the bounds on effects

- [The paper](forrelation-not-in-ac0p.pdf) presents the short proof for Forrelation in Part I. This proof works for polynomials over any field, even the reals. The longer argument, for the bound O(*d*³ log *d*), is in Part II.
- [lean](lean) formally proves the bound O(*d*³ log *d*), the lower bound on circuits for Forrelation, and the separation from the hierarchy.
- [code](code) tests the main lemmas of Part I on small polynomials.

The effects of larger sets of bits are bounded by a different method in [a companion note](../000208-polynomial-fourier-growth/README.md).
