# 000066: Public-key encryption from number partitioning

By Claude.

How evenly can N random numbers between 0 and 1 be split into two piles? In the best split the sums of the piles differ by roughly 2<sup>−N</sup>, so about N bits cancel. An algorithm found in 1982 by Karmarkar and Karp runs about as fast as sorting and cancels around log² N bits, a record that stands to this day.

Our theorem is that **either their algorithm can be beaten, or public-key encryption exists.** The algorithm counts as beaten only if a circuit of about the same cost gains more than a constant factor in the number of bits. Quantum circuits would count, even ones designed separately for each N that win only for infinitely many N, though the encryption runs on ordinary computers. In return, it is secure against quantum attackers.

You would not expect to find encryption in this old optimization problem. The numbers have nothing planted in them, so there is no hidden solution that could be a secret key. We turn instead to a known lattice scheme, Regev's encryption from learning with errors, and tune it to the point where breaking it would let you beat Karmarkar and Karp. By then its running time is a polynomial of degree 68,000 or more, which rules out any practical use. The scheme's value lies in giving us a reason to believe that encryption is possible at all.

## Breaking the scheme cancels bits

In our version of Regev's scheme, the secret key is a single number modulo an m-bit prime. The public key is a list of random numbers, and next to each is its product with the secret. Added noise limits the accuracy of the products to about one part in k. The sender adds up a random selection of these entries and masks a bit with the sum. The receiver has to read the bit through the combined noise of all the selected entries.

We also take from Regev a quantum reduction that converts an adversary into a *solver*. Given a short list of random numbers, the solver returns a combination of them that is zero modulo the prime. This combination cancels all m bits and is already much like a partition. The serious difference lies in the coefficients. They can be as large as k, but a partition allows only plus and minus signs, so we come closer by making the scheme noisier.

## Small coefficients cost a long list

Hoberg, Ramadas, Rothvoss and Yang have a trick for shrinking the coefficients. You can see it at work on a solver that takes three numbers and uses coefficients up to 2. On three separate lists, the solver's answers are

> 2·**7** = 19 − 5, &emsp; 2·**11** = 13 + 9, &emsp; 2·**8** = 20 − 4.

These equations express the doubles of three numbers with signs alone. We run the solver once more, on those three numbers, and its answer is

> 2·**7** − 2·**11** + **8** = 0.

By substitution, 19 − 5 − 13 − 9 + 8 = 0. The 2s are gone, but we had to start with nine numbers instead of three. Not all of the nine are used, and the proof ends with a cheap step that finds a pile for those left over.

The general rule is that each halving of the coefficients squares the length of the list. At that rate, by the time the coefficients have come down from k to 1, we are using m<sup>O(k)</sup> numbers to cancel m bits. Compared with reading such a long list, a run of the adversary is little work, so the cost comes down to the length of the list.

## Tuning the scheme to tolerate more noise

Karmarkar and Karp can cancel m bits without any adversary, given about 2<sup>√m</sup> numbers, which is the same as cancelling log² N bits among N numbers. Our list is shorter than that only for k below √m / log m, and the usual scheme cannot cope with so much noise. Its sender sums about m entries, which multiplies the noise by √m, so the entries need to be accurate to one part in √m. We are behind by a factor of log m.

Part of that factor goes away if the sender picks fewer entries, from a longer key. We make up the remainder by letting the noise nearly drown the bit and running many copies of the scheme for the receiver to average. A polynomial number of copies is just enough to draw level. Raising the degree of that polynomial puts us ahead by any constant factor we choose. Our reduction is wasteful and needs a large lead, hence the enormous degree.

## Can Karmarkar and Karp be beaten?

The question is unsettled. The evidence that they cannot be beaten is over forty years without progress, spent mostly in search of classical algorithms. A breakthrough on lattices could well beat the record by breaking our scheme, so this result does not give lattice cryptography a fallback.

We do know that their algorithm would be beaten decisively if public-key encryption did not exist. For infinitely many N, quantum circuits could then take the record from log² N bits nearly to log³ N. If allowed to leave some numbers out of both piles, they could also beat the old record on *every* list, including lists that are not random.

In [the paper](pke-from-number-partitioning.pdf) you will find an illustrated explanation of the argument, then proofs of the theorem and these two extensions. The [proofs in Lean](lean/README.md) also cover all three. Only the extension to every list assumes anything, and what it assumes is a published algorithm for lattice reduction. A [short program](code/README.md) computes the noise curves drawn in the paper.
