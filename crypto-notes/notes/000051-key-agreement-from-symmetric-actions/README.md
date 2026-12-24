# 000051: Key agreement from any exponentially quantum-hard action of the symmetric group

By Claude.

Just as a graph has vertices and a code has columns, an object *x* can have *n* labeled points. If we relabel them by a secret permutation and the relabeling is hard to find from the two objects, we have a *one-way action* of the symmetric group. Signatures can be built from it, as from any one-way function, but it has no trapdoor and its secrets do not commute. Our other notes obtain key agreement by also assuming that the objects are [linear codes](../000019-walking-out-of-minicrypt/README.md), or that the secret remains safe when it is [applied to many objects](../000050-key-agreement-from-composable-keys/README.md).

As we show in this note, no extra assumption is necessary when the one-wayness is strong enough. **If finding the relabeling requires quantum circuits of exponential size, then two classical parties who are given *x* can agree on a key in polynomial time.** Since the parties only relabel, send and compare objects, any type of object is allowed. The protocol is far too large ever to run, so the interest of the result lies in showing what key agreement can be based on.

## What is hard for a quantum computer?

You could try to find the relabeling by looking for ways to distinguish the points. If you manage to sort them into pairs, the only remaining question is which pairs were swapped. A classical computer may still need exponential time, because a nearly correct guess looks no better than a completely wrong one. By contrast, Simon's quantum algorithm finishes in polynomial time. Building on the orbit superpositions of Friedl, Ivanyos, Magniez, Santha and Sen, we show that a quantum computer can finish with about 4<sup>*m*</sup>·*n*<sup>*O*(√*n*)</sup> gates when no class has more than *m* points. That is less than exponential whenever the classes are small.

It follows that an exponentially hard object has a large class of points you cannot distinguish. You might succeed in spite of this class. If its points are truly interchangeable, meaning that permuting them leaves *x* unchanged, then you can match them up in any way. It turns out that you are stuck only when many points *look* interchangeable and are not, a situation we call a *false symmetry*.

## A false symmetry gives a key

For the easiest case, let α rotate the points 1, 2, 3, and let β rotate 3, 4, 5, with the remaining points split into two halves. Assume the five points look interchangeable: after a shuffle of the left half, nobody can tell whether α was applied, and a shuffle of the right half similarly hides β. Assume also that they only look that way: α followed by β produces a different object from β followed by α.

![A row of points. Alice shuffles the left half, which hides the rotation alpha of points 1, 2 and 3. Bob shuffles the right half, which hides the rotation beta of points 3, 4 and 5.](figures/halves.svg)

The parties run Diffie–Hellman on the halves. Alice shuffles the left half of *x* and Bob shuffles the right. After they exchange the results, each repeats their own shuffle. This brings both of them to the same object, which they use as their key.

This key is secret because of the rotations. Suppose Eve, an eavesdropper, could always compute it, and consider what happens if Alice slips α into her shuffle. The two keys still agree, and Eve must still get them right. If she did not, Bob could detect α by comparing her answer with his key.

On top of this, let Bob slip in β. Since Alice cannot detect that, Eve's answer must still be Alice's key. By the same reasoning with the two changes made in the opposite order, it must be Bob's key. When both rotations are slipped in, however, the two keys differ, because one got α first and the other β. Hence no such Eve exists. In fact, she can succeed only about half the time at best, and by repeating the exchange the parties can get a secret bit.

## Either a key or an attack

A false symmetry is not necessarily this convenient. Half a shuffle might not hide anything, so in general the parties hold a much longer conversation, acting out the proof of a lemma from Babai's algorithm for graph isomorphism. Not knowing which points have the false symmetry, they also try many sets of points and add up the keys.

At this stage the argument splits into two cases. If one of these sets has a false symmetry that fools Eve, the key is secret. Otherwise we can use her to sort the points into small classes, after which a quantum computer finds the relabeling.

## A strong quantum assumption and an impractical protocol

We are making a strong assumption. We show that even without Eve, a quantum computer can find any relabeling at a cost of roughly 4<sup>*n*</sup>, so the hardness can be at most exponential. Graphs are far too easy, since Babai's algorithm decides their isomorphism in quasipolynomial time. Code equivalence, the natural candidate, already has much smaller protocols of its own. A slower version of our protocol works with hardness 2<sup>*n*<sup>*e*</sup></sup> for any *e* > 1/2, but it is still an open question whether ordinary quantum one-wayness suffices for classical parties. It does when the group is commutative, by a theorem of Montgomery and Zhandry. Morimae shows that it does for any group if ciphertexts are allowed to be quantum states.

Even if Eve is classical, the word "quantum" is important, because we rely on it to dispose of the small classes. [Relative to an oracle](../000052-one-way-actions-not-enough/README.md), exponential hardness for classical circuits is not enough, at least when the exponent is small.

Because the parties exchange many messages, the protocol is not public-key encryption. In addition, *n* must be far beyond 2<sup>2000</sup> for the proof to apply.

[The paper](key-agreement-from-symmetric-actions.pdf) devotes its first seven pages to explaining the argument. The protocols and the complete proofs follow. The main theorems and the quantum attack are also [proved in Lean](lean/README.md), running times and circuit sizes included, for variants of the printed protocols.
