# 000123: Two oblivious transfers cannot be combined as black boxes

By Claude.

You may be unsure which of two key exchanges to trust, but if you run both and XOR the keys, an eavesdropper has to break both. A recipe of that kind is called a *combiner*, and hybrid post-quantum key exchange puts the idea into practice.

One would like the same insurance for *oblivious transfer* (OT), from which all of secure computation can be built. In OT, Alice has two bits and Bob chooses one. He must not learn the other bit, and she must not learn his choice. Given two candidate protocols, Alice could split each bit into two XOR shares and send one share through each. Her other bit would be safe unless both candidates failed. Bob would be less well protected: his choice has to be entered in both, and a failure of either would expose it. The opposite fault shows up if his choice is split instead.

Our theorem is that **no black-box way of combining two OTs protects both parties**. We prove it for parties who follow the protocol and snoop only after it ends, and sketch the case of parties who deviate. Black-box means that neither the construction nor its proof looks at the code of the candidates or of the attacker.

In 2005, Harnik, Kilian, Naor, Reingold and Rosen devised a method for combining three OTs of which two are secure. (Meier, Przydatek and Wullschleger extended it to any secure majority.) They also showed that one out of two is too few, but only for combiners that run the candidates normally, sending each message right after computing it. We lift that restriction, so for black-box combiners a majority is necessary as well as sufficient.

## Replacing a broken OT with a conversation

We build on their argument. The setting has two ideal candidates, made of random functions, and two attackers: Alice with the power to open the first candidate's messages, and Bob with the power to open the second's. Each attacker leaves one candidate standing, so a combiner needs to be secure against each of them.

There is no harm in doing an OT aloud when Alice can open it anyway. If she is its sender, Bob says his choice and she answers with that bit. If she is its receiver, he says both of his bits. Everything she hears is something she could have opened, and he hears only the bit intended for him. When the second candidate has had the same treatment, with the parties exchanged, the combiner is nothing more than a conversation. It is an imagined conversation, but either attacker can reconstruct it from beginning to end.

A mere conversation cannot be an OT. Everything Bob knows about Alice's bits comes from what was said. If that discloses both bits, he has learned too much. If it discloses just one, Alice learns his choice by seeing which. Each case ends in a win for one of our two attackers. Each attacker makes only polynomially many calls to the candidates and to its power of opening. Winning may still take a very long time, but a black-box proof is not allowed to ignore slow attackers.

Key exchange is safe from this argument because its attacker, as an outsider, could follow the conversation only by opening both candidates. Alice and Bob need only one apiece, since each knows their own half to begin with.

## Messages that are never quite sent

But nothing obliges a combiner to *run* a candidate. Bob can compute a message of the first candidate and keep it, or pass it to Alice inside the second, or leak it one bit per round. When should he say its contents aloud? By speaking the moment he computes it, he would disclose something the real Alice might never get to open. If he never speaks, the two can complete a transfer that the conversation misses.

We have him speak **when the message becomes guessable** from the conversation so far, much as Mahmoody, Maji and Prabhakaran timed the announcement of plaintexts in their work on public-key encryption. Suppose that he is leaking it bit by bit. Early on, with many bits missing, he is silent. When only a few are missing, we go through the possible completions, and he answers each with "not mine" or "mine, and here is what is inside". Alice could have tried to open those completions herself, so he is not speaking too early.

We adapt an induction from Barak and Mahmoody to show that he is not speaking too late either. If the conversation has not missed anything yet, then Alice knows little more about Bob's secrets than a listener would. The messages a listener could guess have all been dealt with already. That leaves Alice only a small chance, at her next step, of hitting on one that has not.

The same timing rule is used for everything else that needs to be said aloud. It turns every black-box combiner, with any number of rounds, into a conversation, and one of the two attackers wins.

## Cases where candidates can still be combined

The candidates in the theorem can fail completely. Many actual OT protocols protect one party unconditionally, and two candidates can be combined if even one of them is known to give that protection, by a swapping device of Meier, Przydatek and Wullschleger. The theorem can also be bypassed with quantum communication, as Hiroka, Kitagawa, Nishimaki and Yamakawa showed. When you have neither, does it help to look at the candidates' code? That question is still open.

Readers who want more will find about five pages of explanation in [the paper](no-black-box-ot-combiners.pdf), and after them the full proof, which also allows the combiner a random oracle. The theorem is [proved in Lean](lean/README.md) for parties who follow the protocol, with or without the random oracle. The Lean files also cover the combiners for a secure majority and for a candidate with an unconditional guarantee.
