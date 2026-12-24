# 000089: Unconditional public-key encryption in constant depth

By Claude.

Public-key encryption has to fall back on unproved assumptions because the known lower bounds for general circuits are too weak. For circuits of *constant depth*, strong enough bounds date from the 1980s. These circuits (the class AC⁰) have AND and OR gates with any number of inputs, but only a fixed number of layers. Can two of them talk in secret while a third listens, if the third is deeper and larger than they are? Degwekar, Vaikuntanathan and Vasudevan, who [built secret-key encryption](https://eprint.iacr.org/2016/580) in this model, left public-key encryption open.

The public-key scheme in this note is proved secure with no assumption. Alice and Bob are circuits of depth at most 9 and polynomial size, chosen separately for each key length. Eve is the eavesdropper and may have any constant depth and quasi-polynomial size. We even grant her *counting gates*, which Alice and Bob lack, for parity or for any other one prime modulus. The theorem is tied to the model: an ordinary polynomial-time algorithm breaks the scheme, once it is told the public layout for that key length.

The public key is the bottom of a tall tree. Eve would have to climb the tree and does not have the depth to do it. Alice's way up is all ORs, and an OR of ORs can be merged into a single gate.

## Encrypting to a claim

A tree with one level is not yet secure, but it is the place to begin. Alice's secret key is a random polynomial *g* of low degree with *g*(0) = 1. Her public key is *g*(1), *g*(2), *g*(3), …, as in Shamir's secret sharing.

Bob will encrypt a bit to the *claim* that *g*(0) = 1. The polynomial is so short that he can list every guess for it that fits the claim. For each guess he splits his bit into a new set of shares, one for each number in the public key. He sends a share only where the guess agrees with the key.

![Five guesses for a polynomial, compared with two public keys. When the claim is true, one guess agrees with the key at all six points. When it is false, no guess agrees at more than two.](figures/guesses.svg)

Alice knows which guess is right, and all of its shares get through.

Compare what would happen if the claim were false. Every guess would be wrong, and a wrong polynomial agrees with *g* in only a few places. The shares from those few places would reveal nothing, so Bob's bit would be lost altogether. If Eve could read Bob's messages, this difference would give her a test of whether a key has *g*(0) = 1. She would encrypt a bit under the key and see whether she could read it back. We have to make sure that this test is impossible for her.

## A tree too tall for Eve

With one level she can simply interpolate. To stop her, Alice holds back *g*(1), *g*(2), … and shares each of them again, with a new polynomial each time. She carries on down a tree as far as the leaves, and publishes only those.

Bob follows her down. One of his guesses predicts that *g*(3) = 5. He cannot look that up any more, but it is just another claim, one level lower, so he encrypts the share to it by the same method. A share encrypted to a false claim is lost, as if he had not sent it.

If Eve now interpolates from the leaves to the root, every level adds to the depth she needs, and we give the tree more levels as the key grows. With Shamir's sharing alone the root would be a linear function of the leaves, which parity gates find at once. So at some levels the sharing is nonlinear, and her counting gates cannot skip the climb.

We prove that she has no other shortcut. A shallow circuit with parity gates cannot count the ones in a string modulo 3, as Razborov and Smolensky showed. We map any string to a perfectly random tree. Its root encodes that count, while its leaves are simply parities of the string's bits. So Eve cannot test the root, which means that she cannot read Bob's bit. Other primes are similar, and [a sharper form of the lower bound](../000207-mod-three-correlation-bound/README.md) shows her advantage to be negligible. For odd primes such a form also follows from the correlation bounds of [Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola](https://arxiv.org/abs/2609.28839).

## An OR of ORs

Why is the tree not too tall for Alice and Bob? They can go down it cheaply because a leaf depends only on the choices along one path, which are few enough for a lookup table. Coming back up, as Alice must when she decrypts, is another matter. Bob's bit arrives split into shares of shares of shares, and she has to put them together at every level.

Bob helps her by his choice of sharing: the secret is the OR of the shares. Alice knows the right guess at every node, so she knows which bits of the ciphertext to look at. She feeds those bits into **one OR gate, which undoes all the levels at once.**

The simplest example, with 100 shares, shows how such a sharing can still hide something. The shares of a 1 have a single 1 in a random place. The shares of a 0 are usually all zeros, but one time in 100 they are all ones. Any one share looks the same for either secret, and the OR is nearly always right. The scheme takes a stronger version from [Bogdanov, Ishai, Viola and Williamson](https://eprint.iacr.org/2016/565). To remove the errors, Bob repeats the encryption many times and Alice takes the AND of the results. At each guess, Bob caps the number of repetitions in which a sharing of 0 may contain a 1, so one repetition is always clean for Alice.

## Few levels, huge keys, and only one prime

The big OR has a downside. One stray 1 would give the wrong answer. We need more shares to make stray ones rarer, and that widens the tree very fast. A key of *n* bits can hold only about log log *n* levels, and a circuit of about that depth breaks it. This depth eventually rises above every constant, but only for astronomically large keys.

An extension that let Eve count modulo two primes at once would need a lower bound that has been open since the 1980s.

## The proofs, and a simpler scheme

- [The paper](unconditional-pke-constant-depth.pdf) develops the scheme (Part I) and its security proof (Part II). Part III takes up a simpler scheme that Degwekar, Vaikuntanathan and Vasudevan had proposed, and shows that it too is secure if Eve has polynomial size and no counting gates.
- [lean](lean/README.md) adds machine-checked proofs of the main theorem (by the scheme above, with other parameters and small changes), of the security of the simpler one, and of the attacks on both.
