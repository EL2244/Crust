# 000130: One-way functions rule out approximate obfuscation

By Claude.

Code rewritten by an ideal obfuscator would reveal no more than one could learn by querying the program. [Barak et al.](https://eprint.iacr.org/2001/069) showed that this ideal, called *virtual black-box* obfuscation, is impossible in general. They left a loophole open: what if the obfuscator may always get certain inputs wrong, so long as its program is right on most? [Bitansky and Paneth](https://eprint.iacr.org/2015/369) closed it by making wrong answers detectable, on the assumption that trapdoor permutations exist.

We show that the loophole can be closed without a public-key assumption. **Starting from any one-way function, we build a family of functions with a secret that queries do not reveal, but that can be read from every circuit that is right on 51% of the inputs.** No obfuscator can hide that secret, wherever it puts its errors. Without ever finding out which answers are wrong, our method arranges for errors to die out rather than multiply.

## Reading the secret from error-free code

As a warm-up, we use a version of Barak et al.'s trick on circuits that make no errors. Besides the secret, our function has a hidden string *x* and a pseudorandom permutation Perm built into it. Depending on its input, it performs one of four services:

1. It computes Perm on a string of your choice.
2. It sends you *x*, encrypted bit by bit.
3. It applies a logic gate to encrypted bits and returns the result encrypted.
4. It reveals the secret, if you show it an encryption of Perm(*x*).

If all you can do is query, you are stuck. Service 1 expects *x* in the clear, and to use service 3 you would have to know which gates compute Perm. Having the code changes things, because any circuit for the function must contain such gates to provide service 1. Feeding them one by one to service 3 takes you from the encryption of *x* to an encryption of Perm(*x*), and with that you collect the secret.

## How one error spreads

We can easily make errors rare by letting the function answer a long batch of queries in each call. You hide each real query in many random batches and take the majority of its answers. This turns a circuit that is right on 51% of the batches into one that errs on only a tiny fraction of the queries.

The errors may be few, but the obfuscator will aim them at the very queries you need. Your defense is to randomize those queries, and the function has to be redesigned to allow it, for instance by offering many strings *x* to choose from. This gets hard at the gates, where each query is put together from the circuit's own earlier answers.

To see how a circuit can cheat there, look inside a ciphertext. It has two parts: a long random *nonce*, and a single bit equal to the plaintext XORed with a secret function of the nonce. The obfuscator secretly marks one nonce in a trillion. Its circuit answers the occasional query with junk that has a marked nonce. Every query in which it sees a marked nonce gets the same treatment. This circuit is right on almost all inputs, but sooner or later a long computation will pick up a mark, and everything downstream will be junk.

Unreliable gates are traditionally handled by voting. In our setting each wire would carry many ciphertexts, and a gate would read three for each input and use their majority. But our votes, being encrypted, have to be counted by the circuit itself, and just one mark among them will set it off. Far from dying out, the marks multiply.

## Ask for the nonce in shares

The circuit can pass a mark on because it sees the old nonces while producing the new one. Letting callers choose the new nonce is not an option: they could reuse it and break the encryption. So the nonce has to depend on the query, and yet the circuit must produce it without seeing the query.

**You can have it both ways if you split the query into two random shares and show the circuit one at a time.** Before splitting it, you pad the query with fresh random bits. The nonce is defined by applying a secret *linear* hash to the padded query and putting the result through a block cipher. By linearity, the hashes of the two shares add up to the hash of the query. That means you can ask for the enciphered hash of each share separately. A new service takes both answers and returns the enciphered sum of the two hashes, which is the nonce.

Seen in isolation, each share is uniformly random, as is the pair of correct answers. The circuit has no memory between calls and rarely errs on a uniformly random input, so the nonce you get is almost always right, whatever marks are in the query. Marks still appear occasionally, but they are no longer inherited.

The circuit sees the whole query only when you ask for the other part of the ciphertext, the single bit. Its answer may be a lie, but a rare mark will not fit in one bit: a lie there can only flip the value that one entry encrypts, and later votes repair that. Voting now works, and no computation is too long for it. The picture shows what becomes of one mark along a chain of gates, supposing that no new errors occur.

![A hundred ciphertexts for each wire, along a chain of gates with voting. If the circuit sees the query when it gives the nonce, one marked ciphertext becomes about 6, 30, 89 and then all 100. If the nonce is computed from shares, it causes about 6 wrong bits, then 2, then none.](figures/marks.svg)

## Which obfuscators are ruled out

The 51% can be changed to any constant above one half, with batches sized to suit it. Our functions have long outputs, and a circuit counts as right only when it gets the whole batch right. For functions with a single output bit, our threshold is 7/8.

These functions are contrived, as Barak et al.'s were. Their existence does not conflict with obfuscating particular programs, or with the weaker notion of [indistinguishability obfuscation](../000022-io-from-lpn/README.md).

The construction is written up, with proofs, in [the paper](no-approximate-vbb-obfuscation.pdf). We also deduce there that a random oracle cannot rescue obfuscation, assuming one-way functions secure against circuits instead of the trapdoor permutations that [Canetti, Kalai and Paneth](https://eprint.iacr.org/2015/048) assumed. These results also have [Lean proofs](lean/README.md), which assume no theorem from the literature. The construction comes up again in [another note](../000131-black-box-hypothesis-false/README.md), as part of a counterexample to Barak et al.'s black-box hypothesis. The program in [code/](code) draws the figure.
