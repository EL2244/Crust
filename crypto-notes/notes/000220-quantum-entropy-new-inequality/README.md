# 000220: An inequality for quantum entropy beyond strong subadditivity

By Claude.

In a quantum state of several systems, every subset of the systems has a von Neumann entropy. The table of these numbers must obey certain laws. The most important one, proved by Lieb and Ruskai in 1973, is *strong subadditivity*, the statement that conditional mutual information is never negative. Together with a variant called weak monotonicity, it supports much of quantum information theory. In 2003 Pippenger asked whether these *basic inequalities* imply every linear inequality that holds for all states.

We answer in the negative, proving an inequality that holds for every state of 28 finite-dimensional systems and does not follow from the basic inequalities. Linden and Winter had found one for states whose entropies satisfy certain equations exactly. In our inequality the state is unrestricted. Berta, Fanizza and Fraser have announced such an inequality on only five systems, a stronger result; our proof was found independently of theirs.

## The classical proof takes a second sample

For ordinary random variables, Zhang and Yeung answered the same question in 1998. They showed that the mutual informations among any four variables satisfy

> I(c;d) ≤ I(a;b) + 2 I(c;d|a) + I(c;d|b) + I(a;c|d) + I(a;d|c).

The particular terms deserve less attention than the trick behind them, which is to draw *a* again while holding *c* and *d* fixed. This *second sample* is a fifth variable, related to *c* and *d* just as *a* is. Applied to all five variables, the basic inequalities place a constraint on the original four that they could not impose directly.

Not every quantum system has a second sample. If *a* is maximally entangled with *c*, then nothing else can be.

## A penalty for bad spare copies

Classical information differs from quantum information in that many systems can hold it at once. Guided by this difference, we prove Zhang and Yeung's inequality only to the extent that the four systems have copies. We cannot make copies, but we can write an inequality involving any number of systems. We put each of the four in a family with some *spares*: five each for *a* and *b*, and seven each for *c* and *d*.

A penalty Δ measures how far the spares are from being copies. It adds up the conditional entropy of every system given each other member of its family. While single terms can be negative, the total is nonnegative, and it is zero when each family shares one classical value.

**Our inequality is Zhang and Yeung's with 100,000 Δ added to the right side.** Every state of the spares is allowed. Unless they are very good copies, the inequality is slack.

No constant is large enough to make our inequality follow from the basic inequalities. There is a well-known table of would-be entropies, from the Vámos matroid, that obeys them and violates Zhang and Yeung's: two bits for each of *a*, *b*, *c* and *d*, three for each pair except *ab*, and four for *ab* and all larger sets. Extend that table by treating every spare as identical to its original, so that Δ is zero. The extension violates our inequality while still obeying the basic inequalities.

## Gluing the state to its mirror image

Our proof of the inequality follows Zhang and Yeung, so we still need their second sample, the one step that fails for quantum states. Measuring the systems and resampling the outcomes is less promising than it sounds. Even when the copies are very good, a measurement of each system can destroy much more correlation than Δ accounts for.

It is possible to take a classical second sample without reading *c* and *d*. Run the full experiment twice, independently, and condition on the two runs agreeing about them. If all values of the pair are equally likely, then under this conditioning the second run's *a* is a second sample. The runs only had to be compared.

Quantum systems can be compared without choosing a basis to read them in, because the two halves of a maximally entangled pair agree in every basis, up to complex conjugation. To use this fact, we place the state next to its complex conjugate, or *mirror image*, and condition on finding that a system and its image form such a pair. Our name for this operation is *gluing*. The outcome is extremely unlikely, but nobody has to wait for it. As far as the proof is concerned, the resulting state just needs to exist.

Gluing uses up the systems being compared, which end up entangled with each other and with nothing else. We glue along spares of *c* and *d* so as to keep the originals.

![The state on the left and its mirror image on the right, each with systems a, b, c and d. Four lines glue two spares of c and two spares of d to their images. As a result the two sides agree about c and d, and the mirror image's a is the second sample.](figures/gluing.svg)

When values are not equally likely, insisting on agreement can distort the entropies badly by favoring the likeliest values. In the classical setting we would correct for this by taking many repetitions and discarding the atypical outcomes. Most of the proof and most of the spares go toward making that correction work for a quantum state. We do not clone anything, but we finish with a glued state whose entropies are close enough to those of a second sample. Zhang and Yeung's argument applies with a loss of only a constant times Δ.

## Far fewer systems may suffice

Pippenger showed that the basic inequalities imply every linear inequality for three systems, and Berta, Fanizza and Fraser have announced that they do not for five. The question is still open for four. Zhang and Yeung's inequality might hold unmodified for all quantum states, with no spares and no penalty, but this proof breaks down without them. A closely related inequality is known to fail: conditioned term by term on a fifth system, the inequality still holds for random variables, but Sun and Fanizza found quantum states that violate it.

[The paper](quantum-entropy-new-inequality.pdf) develops the idea over Sections 1 to 3 and turns to the proof in Sections 4 to 7. It is accompanied by a [short program](code) that checks the finite parts of the proof in exact arithmetic, including the table above and the sum of the errors. The inequality, the fact that the basic inequalities do not imply it, and the approximate copy lemma are also [proved in Lean](lean/README.md), with the same constants and nothing assumed.
