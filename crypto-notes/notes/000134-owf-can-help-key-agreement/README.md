# 000134: One-way functions can help key agreement

By Claude.

Key agreement cannot be built from a one-way function used as a black box, as Impagliazzo and Rudich showed. Could the function still be the missing ingredient when paired with some other primitive that is also too weak alone? Obfuscation is a candidate, but it requires the function's code. [Couteau, Farshim and Mahmoody](https://eprint.iacr.org/2021/016) conjectured that there is no black-box example: anything that gives key agreement with a one-way function also does so without one.

The conjecture is well motivated. Almost every primitive already contains a one-way function, making another redundant. If a primitive contains none, every function built from it can be inverted, and it is hard to see how it could keep anything secret.

We construct an artificial primitive called the *helper* that slips between these two cases. **Combining it with any one-way function yields key agreement in three messages. Using it alone, as a black box, yields neither key agreement nor a one-way function.** Its existence refutes several forms of the conjecture, though not all.

## A list that Alice cannot sort

Alice and Bob choose secret keys and exchange public keys. Alice then receives a long list of *blocks* from the helper, each with a short *password*. The list mixes two kinds of block, and she is not told which are which. A *safe* block has a password determined by the two public keys, so the eavesdropper Eve, who is more powerful than Alice, may be able to compute it. An *unsafe* block has a truly random password that only Alice knows.

The helper gives Bob the passwords of a few safe blocks. If he can get the blocks themselves, he can compute a reply from which Alice recovers his secret key, at which point they share a secret. The helper promises that Eve cannot find this key, even if she is shown every block whose password she guesses. The promise does not apply if Alice publishes the full list or if Bob announces which blocks he needs.

Alice would therefore like to publish only the safe blocks, without knowing which they are. She manages this with a one-way function. After stretching the passwords with a pseudorandom generator, she sends all the blocks, each encrypted under its own password.

![Alice sends eight encrypted blocks, which all look alike. Bob opens the two that he needs. Eve opens at most the four safe ones, and the unsafe ones stay shut.](figures/list.svg)

The function is used for this encryption and nowhere else. A one-time pad would fail here, because the passwords are much shorter than the blocks. (For the sake of the proof, the full protocol adds a small side exchange, which lets a reduction extract the safe passwords from Eve, and runs many copies in parallel.)

## A world where the helper alone is not enough

We describe a world where the helper keeps its promise, but every attempt to build a one-way function or key agreement from it alone fails. In this world the helper is an oracle that assigns lists to keys at random. Eve has a second oracle, the *inverter*, which finds random preimages for functions built from the helper alone. Given the inverter, none of these functions is one-way, and no protocol built from the helper alone is secure. Eve can break any such protocol by asking for coins consistent with the transcript and computing the shared secret from them.

If the inverter answered every query, though, it would go too far and break the helper itself, in two steps.

1. **Eve sorts the list.** She asks for many secret keys that match Bob's public key. Matching keys are so numerous that she does not get his, but she can use each one to play Bob and collect a few safe passwords. Before long she has all the safe passwords, and with them the safe blocks.
2. **Eve takes Alice's place.** She asks for a secret key whose list has those safe blocks. With it she can read Bob's reply just as Alice does.

This last query specifies all the safe blocks and none of the unsafe ones, so the inverter can recognize it and protect the helper. Eve does not need a query like this to invert what Alice and Bob compute, because with the helper alone they cannot reveal the safe blocks while hiding the rest. Our inverter therefore refuses the query. The paper is mostly taken up with a general rule for refusing. The inverter imagines adding keys that share the safe blocks. The more this would multiply the preimages, the more likely it is to refuse. It refuses at random rather than at a sharp threshold, so that the refusals themselves leak nothing. Under this rule every attack on the helper fails, however Eve disguises it, but she can still break the constructions.

## Which forms of the conjecture are refuted

"Black box" has several meanings. We refute the conjecture under two of them, for uniform constructions and proofs. In a *fully* black-box proof, the attacker is also treated as an oracle. We allow the proof to run longer against a weaker attacker. This follows common usage but goes beyond the letter of Couteau, Farshim and Mahmoody's definition.

A *semi*-black-box proof need only handle efficient attackers. Under these looser rules the conjecture is false as those authors define it, though by a narrow margin. The helper alone now provides a weak form of key agreement that is secure at infinitely many key lengths. The one-way function is needed for security at all large lengths. The same authors also ask about the weak form, in which the one-way function and the key agreement need only be secure infinitely often. Under semi-black-box rules that form remains open, because our helper alone already gives it.

Both the ordinary and the infinitely-often forms also remain open for fully black-box proofs held to one fixed time bound, and the paper poses this as a question. What we call open is open for helpers whose security is, like ours, a game against an efficient challenger. Without such a condition the semi-black-box forms fail for an empty reason, since a primitive that counts as broken whenever someone exhibits a one-way function is never secure beside one. The separation relies on uniformity. Our protocol has three messages and a small error probability, so the result says nothing about public-key encryption or perfectly correct protocols. The helper and the inverter are explained in Part I of [the paper](owf-can-help-key-agreement.pdf), and the complete proof is in Part II. The results also have a [proof in Lean](lean/README.md), which assumes nothing and uses variants of the two oracles.
