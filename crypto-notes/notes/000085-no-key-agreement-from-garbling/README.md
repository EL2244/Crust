# 000085: No black-box key agreement from garbled circuits

By Claude.

As an attempt at key agreement from any one-way function, the following protocol almost works. Alice builds a cipher from the function and wires in her secret key. She garbles the circuit by Yao's method, so that it can be run but not read. Bob picks a random string to be their key and uses the circuit to encrypt it for her. The garbling itself can be done with only a one-way function. By working on the function's code, it also avoids the theorem of Impagliazzo and Rudich, which rules out key agreement from a black-box one-way function.

The attempt goes wrong because a garbled circuit is only safe for one input. Bob cannot run it until he has a *label* for each input bit: one string if the bit is 0, another if it is 1. Alice can send all the labels and leave her key unprotected, or she can send the labels of just one input and leave Bob no choice.

**We prove that even the most ingenious protocol cannot get around this if it treats garbling as a black box and does not otherwise use the function's code.** [Garg, Hajiabadi, Mahmoody and Mohammed](https://eprint.iacr.org/2018/555) gave a proof for two messages and a sketch for any constant number. They asked what happens with polynomially many messages, and with circuits that themselves garble or evaluate other circuits. One idea answers both questions: a garbled circuit gives its garbler just one more turn in the conversation.

## Queries that belong to nobody

The setting is an ideal world, where the one-way function is a random hash, garbling is an oracle, and the cost of an algorithm is the total length of its queries. The garbling is as secure as promised, but no more. The oracle shows the circuit to the eavesdropper, Eve, the moment she finds the labels of two different inputs. A black-box proof of security would have to hold in this world too, so breaking every protocol there proves our claim.

Protocols that use a hash alone are open to a well-known attack. Bob has two ways of learning about Alice. He receives her messages (which Eve also sees), and he can hash points she may have hashed, as in Merkle's puzzles. After each message, Eve keeps up with him by hashing every point that either party has a noticeable chance of having hashed. Then she always knows nearly as much about Alice as Bob does, including the key.

This attack runs into trouble with garbling. When Bob evaluates Alice's circuit, it can hash points that neither of them has hashed. Bob cannot see those points. Alice may never learn which input he used, so she cannot reconstruct them.

## One more turn

Eve makes no attempt to predict Bob's input and simply tries any set of labels with a noticeable chance of being valid. Since she knows about as much as he does, she can find any labels he can.

All the while, she pretends that the oracle for evaluation does not exist and that she is putting her questions to Alice in public.

| Eve tries | Alice | Alice's extra queries |
|:-|:-|:-|
| wrong labels | says "invalid" | none |
| a first valid input | runs the circuit herself, and announces the output | one run |
| a second valid input | publishes the circuit | none |

In every case the answer agrees with the oracle's. The oracle can be taken away from Bob as well, since by the time he has a valid input, its output or the whole circuit is almost always public. This imagined conversation has the advantage that every hash query is made by a party who sees it. The garbled circuit is now one more turn for Alice in a conversation with a hash alone, the sort of conversation Eve knows how to attack.

## Why length and nesting do not matter

The extra turns add little to the cost. It is much less work to run a circuit in the clear than to garble it by Yao's method, and our oracle reflects this: a run costs at most a quarter as much. The runs may garble new circuits, which get turns of their own, but with this ratio a protocol of cost *n* still grows only to

> *n* (1 + 1/4 + 1/16 + …) = 4*n*/3,

however many messages it has. We owe the rule of one output or the whole circuit to Garg et al., but the garbler in their proof has to predict the inputs by simulating the other party many times. Those simulations multiply the protocol's cost with every message. Our garbler just waits to be asked and bears no cost for Eve's wrong guesses. [Mahmoody, Maji and Prabhakaran](https://doi.org/10.1007/978-3-642-54242-8_11) removed the decryption queries from protocols with ideal public-key encryption in a similar way: whoever made a ciphertext announces its plaintext once the other party is likely to be able to decrypt it.

What if Alice's circuit evaluates one of Bob's, which she cannot run herself? Bob's circuit has to fit inside hers, so it is smaller. Eve always asks about the smallest circuit first, and in this order Alice gets her turn after Bob has announced what she needs.

If the protocol has cost *n* and at most *n* messages, the whole attack costs Eve O(*n*<sup>7</sup>). She finds the key almost as often as the parties agree on it.

## Would stronger garbling help?

The theorem covers the basic definition of garbling, with classical parties and a black-box proof of security.

Eve finds out from our oracle when labels are wrong. A common form of Yao's scheme, called *blind*, can hide that, and a protocol might count on this extra guarantee. For circuits that do not evaluate one another, a much longer proof shows that blindness does not help either. The case with both blindness and that kind of nesting is unresolved.

Garbling that is reusable, or much shorter than the computation, falls entirely outside the argument. Either property could make a circuit worth more than one cheap turn of its garbler. Nested encodings with strong enough succinctness and security do yield obfuscation, as [Lin, Pass, Seth and Telang](https://eprint.iacr.org/2015/720) showed, and obfuscation in turn yields public-key encryption.

[The paper](no-key-agreement-from-garbling.pdf) spends Sections 2 and 3 explaining the attack and Sections 5 to 7 proving the theorem. Section 4 and the appendix are on blind garbling. The theorem and its extension to blind garbling are both [proved in Lean](lean/README.md).
