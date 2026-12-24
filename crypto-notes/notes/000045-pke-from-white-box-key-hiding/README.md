# 000045: White-box key hiding under leakage implies public-key encryption

By Claude.

Diffie and Hellman suggested that an encryption program for an ordinary cipher could be published as a public key. The program would have the cipher's key built in and be so scrambled that nobody could run it backward. In white-box cryptography, the study of such programs, the most modest goal is only to protect the key against extraction. That goal does not seem useful for public keys. If the program runs both ways, what can the owner of the key do that an eavesdropper cannot?

The owner can walk someone through an encryption one round at a time, and with one kind of cipher this advantage is enough. The key of this cipher is a list of small tables, one for each round. A round begins by mixing the state with a public permutation. It then takes a few bits as an address into its table and adds the entry found there to some other bits. Unlike AES, a cipher of this design reads only part of its key in each encryption. On a secret input the addresses must look random even to the owner. If each mixing ends in a random linear map and the block is somewhat longer than all the addresses and entries of one encryption together, this holds unconditionally.

**Suppose we can compile a random key into a program that keeps the key hard to recover, even if one random entry of each table leaks. Then we can build both public-key encryption and oblivious transfer.**

Hiding the key sounded like a modest goal, but by this theorem a little leakage makes it at least as hard as public-key cryptography. The theorem has not led to encryption from any new assumption, so at present it is more a warning to white-box designers than a recipe.

## Bob withholds one entry

Bob picks a key and publishes its program. Alice picks a secret random input and starts to encrypt it by hand. At each table she announces the address and waits for Bob to announce the entry. He does so every time but the last, when he stays silent.

![Alice's path runs from her input through one announced entry in each of three tables, and stops at the withheld entry of the fourth. Bob's program takes her input straight to the output, and from there she comes back to the same entry from the other side.](figures/withheld-entry.svg)

Alice can finish without his answer. She runs the program on her input, then works backward from the output through the final mixing, which is public. At that point she knows the states just before and just after the last table. The difference between them is the withheld entry, which the parties take as their shared secret.

Eve, who is eavesdropping, has the same program but not Alice's input. An input she picks for herself soon takes her to an unannounced entry, where she loses track of the state. With many tables and good nonlinear mixing, finding an input that passes through all of Alice's addresses is like inverting a hash function. Eve can still try to take the program apart, but she has overheard only one entry of each earlier table, at a random-looking address. This is no more than the leakage that the theorem allows.

## Some table must be hard

We assumed only that the *whole* key is hard to recover, and the last table might be an easy part. If Eve always finds the withheld entry, we can learn the entire last table from her. We read out the leaked entries as if Alice had asked for them, and for any final address we name, Eve tells us the entry stored there.

In that case Bob can give up on the last table. He publishes it and withholds an entry of the one before, which Alice finds by working backward one more round. If Eve is always right about that entry as well, we recover its table and move back again. The whole key cannot be recovered, so we eventually come to a table where Eve is sometimes wrong.

Bob does not know which table that is, so he picks one at random and publishes the tables after it. The parties start from scratch many times and XOR together one randomly chosen bit of each secret. The result looks random to Eve. All this repetition uses more programs than the key has bits, which is far too many to be practical.

## The program is the ciphertext

As described, this is a key exchange with many messages. Bob's answers are only random strings, however, so Alice can come up with them herself and publish the whole conversation as her public key. When Bob wants to encrypt, he writes her answers into his tables and fills the other entries at random. He sends the program, plus the tables he would have published, and masks his message with the shared secret. The scheme is the reverse of Diffie and Hellman's suggestion: the program is in the ciphertext, and the secret key is an input to the cipher.

Alice also has the option of announcing random addresses with no input behind them. If she takes it, she misses the secret without Bob being able to tell. Her freedom to choose gives us oblivious transfer. The parties run two exchanges, and Bob masks one message with each secret. Alice uses a real input only in the exchange for the message she wants, so she learns that message alone, and Bob cannot tell which one it was.

## Can a program hide its key under leakage?

Such a program exists in an idealized model, where there are many rounds of random permutations and the program can be run but not read. We also build one from a lattice assumption, learning with errors, although it is the dual form of Regev's encryption in disguise. Its cipher is weak, and the program hides the key by making rare errors.

For a strong cipher, the natural thing to try is running it through an indistinguishability obfuscator. Quite possibly that hides the key, but we show that there is no black-box proof of this from obfuscation and one-way functions alone. In any case, public-key encryption is already known from lattices and from obfuscation. The open problem is to build the program from something not known to give public-key encryption.

The first three sections of [the paper](pke-from-white-box-key-hiding.pdf) go over all of this, with the proofs coming after. The theorems also have [proofs in Lean](lean/README.md).
