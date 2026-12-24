# 000132: Perfect correctness from subexponential security

By Claude.

Decryption occasionally comes out wrong in many public-key encryption schemes. Repetition makes these failures arbitrarily rare without making them impossible, and the difference is important when a dishonest party chooses the randomness. For example, Alice might commit to a bit by generating a public key and encrypting the bit under it. If there is even one bad key under which the same ciphertext encrypts both 0 and 1, she may pick that key and later claim either.

We show that a scheme can be made *never* to fail, without trusted setup or extra assumptions, if it is subexponentially secure. This means that, for some ε > 0, circuits of size 2<sup>*n*<sup>ε</sup></sup> have advantage at most 2<sup>−*n*<sup>ε</sup></sup> against it. We rebuild the scheme so that **a single failing run would be an attack on a miniature version of the original.** No such attack exists, so no run can fail.

The idea also works for key agreement, and it lets us construct a non-interactive commitment from any subexponentially secure one-way function. Commitment, as the simplest case, is the place to start.

## Two openings would make a small circuit

From a one-way function we can construct a pseudorandom function *F*. Assume for the time being that we also have a public function *h* that has no small circuit, although its inputs are so short that we can calculate its complete table of values. The sender commits to a bit by choosing a random key *k* and sending a table over those same inputs:

- for 0, the table of *F*<sub>*k*</sub>;
- for 1, the table of *F*<sub>*k*</sub> ⊕ *h*.

Either table looks random, which keeps the bit hidden until the sender reveals *k*. If one table could be opened both ways, with keys *k* and *k*′, we would have *h* = *F*<sub>*k*</sub> ⊕ *F*<sub>*k*′</sub>. We could then wire the two keys into this formula and get a small circuit for *h*. This contradiction proves that no such keys exist.

The protocol is Naor's commitment, except that the table of *h* replaces the random string the receiver would have to send first. The two sets of tables come from Razborov, who studied them in proof complexity.

## The hard function is an attack

We cannot prove unconditionally that any *h* within our reach is hard enough, but we have already assumed that one task has no small circuit, namely breaking *F*. To put that assumption to use, take a miniature *F* with much shorter keys and let *h* be the brute-force attack on it. Given a string slightly longer than those keys, *h* decides whether any of them makes the miniature's output begin with that string. The honest parties try all of these keys to calculate the table of *h*.

We are now relying on the security of something that everyone breaks, which may sound strange. Brute force is exponential, though, and security excludes only far smaller attacks. We make the miniature large enough to resist the circuit made from two openings. We also keep it small enough that trying its keys is much easier than breaking the full-size *F*. Both conditions can be met when security is subexponential. Razborov, building on an argument of Wigderson, used the discrete logarithm at two sizes in a similar way.

![Four sizes, in their order for very long keys. The circuit made from two openings is smaller than any attack on the miniature, so the commitment binds. The honest work of trying all the miniature's keys is far smaller than any attack on the full-size F, so the commitment hides.](figures/sizes.svg)

Mahmoody and Pass proved that no black-box reduction gets such commitments from one-way functions. We do not contradict them. Their reductions must break the one-way function at a size too large for brute force, while our reduction for binding breaks only the miniature.

## Encryption: one key for all the copies

An encryption scheme provides a one-way function, which leads to *F* and *h* by the steps above. The new scheme encrypts the same bit with many copies of the original and decrypts by majority. Each party picks a single secret key *k* and runs copy *i* on the random bits *F*<sub>*k*</sub>(*i*) ⊕ *G*(*i*), where *G* is a public table. From an eavesdropper's point of view, these bits are as good as fresh randomness.

A simple case shows why the majority is always right. Imagine a scheme that uses two random bits and fails when both are 0. Then copy *i* fails exactly when *F*<sub>*k*</sub>(*i*) = *G*(*i*). If some key made half of the copies fail, the small circuit *F*<sub>*k*</sub> would guess half of the table, while blind guessing gets only a quarter right. But a method going back to Nisan and Wigderson constructs the table from *h* so that any success like this yields a small circuit for *h*. A failure would again be an attack on the miniature. The argument is much the same for any scheme that fails at most a quarter of the time.

Bitansky and Vaikuntanathan presented this construction with a separate key for each copy. A small circuit has no room for that many keys, so their version relies on a function that is exponentially hard for nondeterministic circuits, which must be assumed separately.

## The miniature costs time and security

The result is theoretical. The honest parties run slower by a quasi-polynomial factor, and we must shorten all the keys to restore polynomial time. Shortening them leaves the new scheme polynomially secure but no longer subexponentially secure. For both the original and the new scheme, security is against eavesdroppers only.

The weaker the original scheme, the larger the miniature must be before a failing run qualifies as an attack on it. At *half-exponential* security *s*, where *s*(*s*(*n*)) is about 2<sup>*n*</sup> (a level between quasi-polynomial and subexponential), the honest parties work as hard as the attacker and the idea breaks down. We show that every relativizing proof for encryption breaks down at the same point.

[The paper](pke-perfect-correctness.pdf) opens with these ideas (Sections 1 to 6) and continues with the proofs. Another of its results is that polynomial security suffices if *h* is obtained from the standard assumption for derandomizing BPP: for some ε > 0, some function computable in time 2<sup>*O*(*n*)</sup> on *n*-bit inputs has no circuit of size 2<sup>ε*n*</sup>. All of its theorems have [Lean proofs](lean), which take a different route to the table *G* and to the limit on relativizing proofs.
