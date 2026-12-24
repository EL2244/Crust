# 000096: Over a prime field, Shamir's scheme survives a leak from every share

By Claude.

Shamir's scheme promises to split a secret among *n* parties so that any *t* of their shares determine it and fewer reveal nothing. It does not promise protection from an adversary who learns a little about *every* share, perhaps through a side channel. Allow her one yes-or-no question about each share, and leave the questions entirely to her. Do the *n* answers tell her anything about the secret?

They can if the scheme is run over a binary field. Over a prime field, Benhamouda, Degwekar, Ishai and Rabin showed that she learns almost nothing if the threshold *t* is about 0.9*n* or higher, and they conjectured that it could be lowered to any constant fraction of *n*. Later papers lowered it to about two thirds and then to just under one half, and Hwang, Maji, Shkredov and Ye showed that every constant fraction works, with the best possible rate of decay, for most choices of evaluation points over very large fields. Secure computation with an honest majority uses thresholds of one half, one third or less, at the points that the system happens to have fixed. Zhang, Wang and Kong have a manuscript whose main result is the conjecture in that generality: every constant fraction, every choice of points and every prime larger than *n*. The proof here was found independently of theirs.

**This note proves the conjecture. At any constant ratio *t*/*n*, with enough parties, her advantage in telling two secrets apart is below 0.64<sup>*t*</sup>.** Every prime larger than *n* and every choice of evaluation points is allowed here too, and the rate of decay is the best possible one. Be warned that our proof needs a number of parties doubly exponential in *n*/*t*, and even 2<sup>2<sup>450</sup></sup> parties are not enough, so it gives no bound for a real system.

## The natural attack fades modulo a prime

The secret *s* is a weighted sum of any *t* shares. Over a binary field the adversary asks for the last bit of each term in this *linear relation*, then takes the XOR of the answers to learn the last bit of the secret.

Modulo a prime, no bit behaves that way under addition. Her best use of the relation, more or less, is to wrap the field around a circle and ask which half of the circle each term lies in. The answers are only rough angles, and the sum smears out as she adds them. Each term multiplies her advantage by 2/π, or just under 0.64.

![Four circles, thickened where a sum of terms from the right half of the circle is likely to lie. One term is certainly on the right. A sum of two or four terms leans to the right, and a sum of eight is spread almost evenly.](figures/fading.svg)

This attack is why our bound is 0.64<sup>*t*</sup>, and we have to prove that no other attack is much stronger.

## Her questions can serve only a few relations

A vast number of different weighted sums of shares all equal the secret. If one set of questions served exponentially many of these relations, advantages that are individually tiny could accumulate.

But the question above was tailored to the share's weight in the sum, and a question can suit at most a short list of weights. At the same time, the vectors of weights that define relations are themselves the words of a Reed–Solomon code. A recent breakthrough on *list recovery* shows that few of the code's words can take almost all their entries from short lists. It is the work of Brakensiek et al., Jeronimo, and Dao et al. Pairing it with a Fourier argument of Maji et al. already finishes the proof for every ratio above one half, as Sun and Wootters and Nguyen point out. Their papers also handle ratios a little below one half.

## Below one half, there are new relations

The square of the secret is a weighted sum of the squares of any 2*t* − 1 shares. An honest majority can multiply secrets because of this identity, which is also a new relation for the adversary. Below one third she gets one among the cubes, and so on. The plot below is drawn for *t* = 3, so the relation among squares has five terms. Her question about each term is again which half of the circle it lies in.

![The probability that the XOR of the five answers is 0 ranges from about 40% to 60%. Plotted against the secret it looks scattered. Plotted against the square of the secret it is a clean cosine wave, as the relation predicts.](figures/squares.svg)

This attack involves more shares, so it fades even faster. It is still a problem for the Fourier argument, which picks up only linear relations and registers these questions as noise. If questions that look like noise can work, what else might?

## Nothing beyond polynomial relations

Our central result is that with enough parties, polynomial relations explain essentially all the dependence among the answers to any set of questions.

Polynomials are not the only candidates. A question could treat the share *x* as an ordinary integer and look at √2 *x*<sup>2</sup>, which acts much like a polynomial over the field but is not one. Gowers's method from additive combinatorics narrows the possibilities to true polynomials and impostors of this sort. We show that if impostors were useful at many parties, they would give rise to exponentially many relations with entries from short lists, in direct contradiction to the bound from list recovery.

In the end, that one counting bound shows both that only polynomial relations matter and that her questions can serve few of them. Those few all involve about *t* shares or more, and they all fade.

## More questions, other schemes, fewer parties

The secret is also safe from adaptive questions, and from a small constant times log *n* of them about each share, with the weaker but still negligible bound exp(−*n*<sup>0.9</sup>). On the other hand, the theorem is false for some linear threshold schemes. A random construction gives one, with a very large prime and a tiny constant ratio *t*/*n*, in which one bit from each share tells two secrets apart with certainty. The safety of Shamir's scheme at *t* = *n*/3 with a few thousand parties is an open problem.

## Proof of the conjecture and code for the example

- [The paper](shamir-prime-field-leakage-resilient.pdf): read Part I to understand the argument, and Parts II and III for its proof.
- [lean](lean/README.md): a formal proof of the conjecture and of the other theorems on this page, with nothing assumed.
- [code](code): run this to compute the small example plotted above.
