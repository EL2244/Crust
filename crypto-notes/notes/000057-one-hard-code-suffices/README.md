# 000057: One very hard code makes random codes hard

By Claude.

Someone secretly picks *t* of the *N* columns of a public binary matrix and publishes their sum. The *decoding* problem asks us to find those columns. The matrix defines a code of length *N*, the secret columns are the *errors*, and their sum is the *syndrome*. At its most basic, code-based cryptography assumes that decoding is hard when the matrix is random. Efficient schemes depart from this and use structured matrices, such as the quasi-cyclic ones in HQC.

If a fast decoder for random codes were ever found, could a cleverly structured code of the same shape keep its full strength? The theorem we prove says no.

> **Theorem.** Take any family of matrices, however structured, with *N* columns and a constant fraction as many rows. Let *t* = *N*<sup>*a*</sup>, for some *a* between 0 and 1. Suppose that their syndromes of *t* errors look random, with exponential security: for some *c* > 0, no attacker gains an advantage of 2<sup>−*ct*</sup> in time 2<sup>*ct*</sup>.
>
> Then random codes of length *n* and constant rate cannot be decoded from *n*<sup>δ</sup> errors in polynomial time, for any δ between 0 and 1.

Decoding random or quasi-cyclic codes is believed to take time exponential in *t*, the most that any code of this shape can offer.

The theorem is informative even if the given family is itself random, because the number of errors can decrease. Exponential hardness at *N*<sup>0.9</sup> errors implies hardness at *n*<sup>0.1</sup> errors, few enough for Alekhnovich's public-key encryption. We also prove the theorem from the worst case, assuming only that every decoder needs exponential time for random errors on *some* code of linear minimum distance. [Aggarwal, Gupta, Nguyen, Tan and Vasudevan](https://eprint.iacr.org/2026/1168) reach equally low noise by a much simpler reduction, from polynomial hardness for a worst-case code and its dual together, and they ask whether the dual can be avoided.

## A ring that closes only with a key

We set out to build a long list of columns that looks random, although a few of them sum to zero. Such a relation is absent from a truly random list, so by finding it a fast decoder would distinguish the two lists and give us our contradiction.

Rather than try to make the given matrix look random, we use its syndromes as one-time pads. Line up pads *m*<sub>1</sub>, *m*<sub>2</sub>, … and list the sums of neighbours. Every link of this open chain brings in a new pad, so the chain looks random. If the last link returns to *m*<sub>1</sub>, the chain becomes a ring and its links sum to zero, but this relation is visible to everyone.

![An open chain of links looks random. A ring sums to zero, visibly. In the third picture each link has many versions, and a few columns from the versions that a key selects form a ring.](figures/ring.svg)

We hide the relation by encrypting *m*<sub>1</sub> and having the chain perform the decryption in steps. A step reads one short segment of the key. Its link now has many versions, one for each value of that segment. All the versions go into the list, each as a block of columns. The true key selects one version of each link. Within that version, the state of the computation selects a few columns. Together these columns recover *m*<sub>1</sub> and close the ring.

The list can be written down from the ciphertext, without the key. Hence, if we had encrypted something else, the change would go unnoticed. Yet that change would leave the chain open, and the list would look random. The actual list must then look random as well.

The pads must be syndromes because a truly random *m*<sub>1</sub> would have to be decrypted bit by bit, and the relation would be too long. For a syndrome, the ring only has to decide which few columns to add. Wherever those columns enter the list, other pads cover them and hide their structure.

## The key is an attacker's lucky guess

The cipher in the ring must have a very short key. We list every value of a segment, so in a list of *n* columns a segment can have at most log *n* bits. We are also limited to a few segments, since each one multiplies the number of columns in the relation. Despite being so short, the key must resist every attacker who runs in time polynomial in *n*.

The list of errors in a tiny code from the given family would be the obvious key, but it is slightly too long. It takes up about *t* log *N* bits, while its security is only about *t* bits because of Prange's attack. The attacker splits the columns into, say, 10*t* intervals and guesses which intervals contain errors. A right guess leaves fewer columns than there are rows, at which point Gaussian elimination completes the attack.

In our cipher, that attack is the decryption algorithm and the right guess is the key. Once we publish some random parities of a syndrome, a holder of the 10*t*-bit key can solve for further parities, which look random to everyone else. The hypothesis of the theorem now makes sense: the key is short because there are many rows, and strong because the hardness is exponential.

A long proof is built around these ideas. In preparation for the ring, we stretch the given code into a much longer one with very few errors. After the ring, we use garbled circuits to make the relation look randomly planted, as a decoder is entitled to expect. At this stage we have a hard random code, but its errors fill a few blocks of columns and it has few parity checks. Two more reductions add parity checks and then pass from blocks to single bits.

## Practical codes are too short for the proof

We assume exponential hardness but conclude only hardness against polynomial time. The proof applies only if the *logarithm* of the length exceeds 2<sup>10<sup>12</sup></sup>. So the theorem shows which asymptotic conjectures can hold together but has no implications for the parameters of HQC or any other scheme.

It also runs in one direction: structured codes may still be weaker than random ones. Attackers on both sides are classical, non-uniform circuits. McEliece's scheme cannot serve as the starting point, because its number of errors is nearly linear in the length.

## The ring, the key and the rest of the proof

[The paper](one-hard-code-suffices.pdf) opens with nine pages on the ring, the key and the garbling (Part I). The proof fills Part II. It passes through the MinRank problem, of telling a secret combination of public matrices plus a matrix of low rank from a uniform matrix. The results it needs on that problem are quoted from the note [Encryption from Plain MinRank, at Any Rank](../000068-pke-from-plain-minrank/README.md).

The theorem is also proved in [Lean](lean), together with its versions for random and for worst-case codes and the results on MinRank that it needs. The definitions and statements take about 120 lines there, on top of a shared library of standard definitions. The formal proof follows the paper's four steps but replaces or bypasses many of our lemmas, and it does not track the length from which it applies.
