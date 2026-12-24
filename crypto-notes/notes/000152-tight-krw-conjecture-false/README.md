# 000152: Tight forms of the KRW conjecture are false

By Claude.

It seems that one can compute *f*(*g*(*x*<sub>1</sub>), …, *g*(*x*<sub>*m*</sub>)) only by finding the values of *g* first and applying *f* afterwards. The conjecture of Karchmer, Raz and Wigderson (KRW) is that Boolean formulas cannot do much better. The measure here is *depth*, the number of levels of two-input ANDs and ORs that a function needs when NOTs are free. Informally, depth is running time on unlimited hardware. The conjecture predicts that for all non-constant *f* and *g*,

> depth of the composition ≈ depth of *f* + depth of *g*.

If that were true, one could stack many layers of small functions into a deep function. This has long been a leading strategy for proving P ⊄ NC¹, the claim that some problems solvable in polynomial time need more than logarithmic depth.

Our result is that **there is a *g* on top of which every *f* is almost free.** A typical *f* on *m* bits has depth about *m*. Yet for infinitely many *m*, there is a non-constant *g*, on 2<sup>*m*</sup> bits, to whose depth no such *f* adds more than a vanishing fraction of *m*. This refutes the *tight* forms of the conjecture, which read ≈ strictly, and also the milder hope that a random *f* adds at least a fixed fraction of its depth on top of every *g*. No assumption enters the proof, even though it uses homomorphic encryption. The strategy for P ⊄ NC¹ is still viable, because it is free to choose a different *g*.

## Apply *f* first, decrypt later

Let the input of *g* be a *time-lock puzzle*: an encrypted bit, together with data from which the key can be worked out, but only slowly. The value of *g* is that bit. Unless the encryption can be broken in some quicker way, computing *g* takes as much depth as computing the key.

The next step is to make the encryption homomorphic. A formula that is given *m* puzzles can now get started before they open. It evaluates *f* on the ciphertexts while it works out the keys, then decrypts once at the end. If the keys take long enough, *f* is finished by the time they arrive.

![Two timelines. The obvious formula opens the puzzles and then applies f. The homomorphic formula works out the keys and evaluates f on the ciphertexts side by side, and then needs only a short decryption.](figures/parallel.svg)

The key differs from puzzle to puzzle, but a scheme built from linear algebra modulo 2 can cope with this. A key is a wide matrix *S*, and an encryption of the bit μ is a tall matrix *E* such that *SE* is μ times the identity *I*. If we choose compatible sizes, decryptions under unrelated keys nest inside one another:

> *S*<sub>1</sub> *S*<sub>2</sub> · *E*<sub>2</sub> *E*<sub>1</sub> = μ<sub>2</sub> *S*<sub>1</sub> *E*<sub>1</sub> = μ<sub>1</sub>μ<sub>2</sub> *I*.

Notice that all the ciphertexts stand to the right of all the keys. Every *f* is a sum of products of its input bits, so we can do its work on the right and multiply by the keys last.

## If the scheme is insecure, the conjecture fails anyway

Gaussian elimination breaks this scheme, but here we care only about the depth of an attack. We prove that any attack would also invert triangular matrices in about the same depth. Inversion is believed to be as deep as we need, though no proof of this is known.

The conjecture itself is a tool for proving things deep. Build a stack of functions, always putting on top the *f* that increases the depth most. If at some point even that *f* adds almost nothing, then the stack up to that point is the *g* we were looking for. If this never happens, the stack gets very deep. But with an algorithm of Cook and Mertz, one can evaluate the whole stack by inverting a single matrix of moderate size. Inversion must then be deep as well, which makes the encryption secure.

Each outcome leaves us with a counterexample. Our *g* is not explicit, because we cannot prove which of the two it is.

## Most strings are not puzzles

The function that opens puzzles is defined only on valid ones, yet the conjecture is about functions defined everywhere. We can give the other strings the value 0, but if we cannot recognize them without the key, *f* is left waiting again. We need a puzzle that is quicker to check than to open.

Our solution splits the key and the bit into *N* shares, which must be XORed together. Next to each share we put a ciphertext for the running total. Validity now breaks up into *N* small conditions between neighbours. We can check a puzzle with an AND of *N* bits, in depth log *N*. Opening it means computing an XOR of *N* bits, which needs twice that depth. We prove that secure ciphertexts do not make the XOR any easier, and that checks which finish halfway are early enough.

On the downside, the input is long. We need exponentially many shares because the keys must stay locked until *f* is done. The depth we save is almost all of *f*, but with so many shares it is only logarithmic in the length of a puzzle.

## Which readings of the conjecture could still hold

The sign ≈ indicates that the composition may fall short of the sum by some unspecified *loss*. Let *f* have *m* input bits and *g* have *n*. The conjecture was already known to need a loss of order log log *n*, and our result increases this to almost log *n*.

| Reading of the conjecture | Outcome |
|:-|:-|
| Tight: the loss is *c* log(*mn*), with *c* < 1 | False |
| The loss is O(log(*mn*)) | False unless the polynomial hierarchy collapses, and false outright if *g* may be left undefined on some inputs |
| The loss is O(log<sup>2</sup>(*mn*)) | Open |
| Weak: under every *f*, **some** *g* adds depth about *n* | Open |

Either open form would still prove P ⊄ NC¹. The natural choice for the weak form is a random *g*, and our counterexamples have no bearing on that case.

You can read more about these ideas in Part I of [the paper](tight-krw-conjecture-false.pdf), where we also explain a second way of checking puzzles that gives the second row. The proofs, for formula size as well as depth, are in Part II. An appendix adds a weaker counterexample, for one particular *f*, that is elementary and has an explicit version. The paper's theorems, including that of the appendix, are also proved in [Lean](lean), with nothing assumed.
