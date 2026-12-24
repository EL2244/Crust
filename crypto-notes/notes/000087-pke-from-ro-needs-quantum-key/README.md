# 000087: Public-key encryption from a random oracle needs a quantum public key

By Claude.

Public-key encryption cannot be built from a hash function alone, by a result of Impagliazzo and Rudich. If the hash is a random oracle, then an eavesdropper with unlimited computing time breaks every scheme with polynomially many queries to it. Quantum cryptography has found a way around this by allowing the public key to be a quantum state, in which case encryption can be built from one-way functions. Unfortunately, a quantum public key cannot be copied or posted in a directory. One would prefer a version where the public key is classical and everything else can be quantum.

Our result is that this is impossible if the hash is used as a black box. **Polynomially many quantum queries break every random-oracle scheme with a classical public key,** even if its algorithms, secret key and ciphertext are all quantum, and even if decryption sometimes fails. It follows that no such scheme has a fully black-box construction from one-way functions. The result answers a question raised by Coladangelo, who asked whether a quantum secret key helps. It also proves a conjecture of Li, Li, Li and Liu, who had settled the case where the secret key is also classical and decryption never fails, and conjectured that errors do not help. Their conjecture has also been proved by [Cakan, Khurana and Tomer](https://arxiv.org/abs/2612.06198) and by [Cojocaru](https://arxiv.org/abs/2612.11454). In the proof we rely on a strong form of the Aaronson–Ambainis conjecture in quantum query complexity. It says that a classical algorithm with polynomially more queries can approximate how often a quantum algorithm accepts, on all but an exponentially small fraction of oracles. It is [proved in a companion note](../000140-aaronson-ambainis-proof/README.md). [Turturean](https://arxiv.org/abs/2611.09773) has also proved the conjecture. Other proofs of the strong form appear in the papers of Cakan, Khurana and Tomer and of Cojocaru, and in the work of [Bansal, Lovett and Sinha](https://arxiv.org/abs/2612.10644).

## What to fake and what to make

The eavesdropper, Eve, cannot count on finding Alice's secret key, which might be a preimage of a hash value in the public key. For this reason, the usual attack *fakes* a key. Eve picks her own input and pretends that it has the right hash. When she decrypts, she uses the oracle patched in that one place. Since the sender, Bob, almost certainly did not look there, his ciphertext is as good in her pretend world as in the real one.

A quantum secret key can be tied to every part of the oracle at the same time. For example, it could include the *sign state*, a superposition of all inputs, in which the hash of each input determines whether its sign is plus or minus. One query makes this state, which decryption can check with one more. If Eve invents the signs, she gets half of them wrong and cannot recover with any small patch. Although this part of the key does not hide anything, she must make it honestly, using her own query.

Thus some parts of a key must be faked and others must be made. A scheme can mix both kinds in one quantum state, and we need an attack that succeeds without being told which parts to fake and which to make.

## Carry the key from an invented oracle to the real one

Eve can at least run a *test*. She uses the public key to encrypt a message to herself, then checks whether a candidate key decrypts it. She sets a pass mark that is not much below Alice's own chance of decrypting with this public key. For the purposes of the test, a quantum key is a superposition of better and worse keys. If these are all above the mark, we say that the quantum key *works*. By running the test forwards and backwards, Eve can measure just whether a key works, without using it up.

1. She invents an entire oracle, along with a secret key that works for this oracle and Alice's public key. The pair is chosen at random from all pairs that work. This step is extremely slow, but it does not use any queries.
2. She divides the oracle's inputs into polynomially many huge blocks and goes through them in order, replacing each block's invented values by the real values. She can do this without reading the block, by forwarding to the real oracle any query the test makes there.
3. After each replacement she measures whether her key still works. When the answer is yes, the measurement has also nudged the key to fit the new oracle. Otherwise she undoes the replacement and repairs the key by a standard rewinding technique, leaving that block invented.

![Eve's oracle as a row of blocks. At first all are invented. They turn real from left to right, except for a few where her key failed the test.](figures/walk.svg)

As an example, consider a key containing both a preimage and a sign state, with the oracle's inputs divided into a thousand blocks. Since the key breaks when Eve replaces the block containing her fake preimage, that block stays invented. Any other replacement flips only about one sign in two thousand, so the key passes 99.8% of the time, taking on the real signs whenever it passes. When she finishes, about three blocks in the thousand remain invented: the one holding the preimage, and about two where a change of signs failed the test. If she used a million blocks, the number would still be about three.

## Why few blocks stay invented

In any scheme, the test makes few queries, so a key can depend heavily on only a small number of blocks. When any other block is replaced, the key's chance of decrypting changes very slightly. These changes could conceivably accumulate until the key sits right on the pass mark, where any replacement can break it.

However, because Eve only ever exchanges random values for other random values, each step is as likely as its reverse. Her oracle and key are a random working pair after every step, no worse than at the beginning. (She is running the Metropolis algorithm, started in equilibrium.) She can also choose the pass mark so that most working pairs clear it by a safe margin.

## What Eve reads first

Eve ends with a working key for an oracle that is real nearly everywhere. This key decrypts Bob's ciphertext roughly as often as Alice's key does, if Bob makes very little use of the invented blocks. To meet that condition, Eve begins by reading the polynomially many values he is likely to query, and those values are never invented. His remaining queries are spread thinly over the blocks.

We also treated the real values as random, although they are biased when the public key is known. Eve responds by continuing to read until no classical algorithm with few queries could detect a bias in the unread values. Her attack is quantum, however, and we must still check that the bias cannot make it fail. This check is our main use of the Aaronson–Ambainis conjecture. The strong form of the conjecture implies that a classical algorithm with polynomially more queries can predict how well her attack will do on any given oracle, apart from exceptions so rare that no short public key can single them out. If the bias made the attack fail, that algorithm would detect it.

## Not ruled out: quantum public keys, polynomial gaps, long conversations

Eve's first step depends on being able to read the public key. Copies of a quantum public key do not necessarily reveal which state it is, and without that knowledge she cannot invent an oracle that fits it.

The number of queries in the attack is a very large polynomial. If the keys have length *n* and the parties make *n* queries, Eve makes O(*n*<sup>564</sup>), or O(*n*<sup>11</sup>) if the secret key is classical. When everyone is classical, O(*n*<sup>2</sup>) queries suffice. Hence quantum parties might still achieve a polynomial gap, like that of Merkle's puzzles, that is wide enough to be useful.

The attack applies to an exchange of two messages, a public key and a ciphertext. It is still unknown whether quantum parties who are allowed to disagree occasionally can establish a shared secret through a long classical conversation.

For an explanation of the attack, see Part I of [the paper](pke-from-ro-needs-quantum-key.pdf). The proof follows in Part II. The attack, with the exponents 564 and 11 above, and the black-box separation are also [proved in Lean](lean).
