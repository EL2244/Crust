# 000041: Public-key encryption from any number of rounds of secret S-boxes

By Claude.

Cipher designers respond to signs of weakness with more rounds. Each round is expected to wipe out more of the structure that an attacker could use. Public-key encryption seems to need structure. The last place to look for it, then, ought to be a cipher with a thousand rounds.

Even so, we can find it in one such cipher. The design follows AES: the block is a square array of words, and a round sends each word through an S-box, mixes each column with a public matrix (our matrices are random), and shifts the rows. We depart from that design in two places. Every S-box in every round is its own secret random table of *N* entries, and these tables are the key. The other change is to split each word in half, mix the halves separately and shift them in opposite directions, so that an S-box is fed by two columns instead of one.

> **Choose any number of rounds, and then make the array wide enough. If this cipher is secure against known-plaintext attacks, then public-key encryption exists.**

The rounds and the width (an odd number) are held fixed while *N* grows, so a block has only *n* = O(log *N*) bits. The attacker is any circuit of size polynomial in *N*. It is given 2<sup>*n*/4</sup> random plaintexts with their ciphertexts. Secure means that its advantage in telling the cipher from a random permutation cannot be above 1/3.

## The structure that rounds don't wipe out

We adopt the construction in [Three XORs and an AND Gate](../000018-pke-from-three-xors/README.md), which builds an obfuscator from scratch and makes a public key with it. Our cipher is not run anywhere in that scheme. The connection is in the security proof, which needs two ingredients that we find in the cipher. The first is a function that looks random but is secretly a *short sum of products*. Each factor must read only a small part of the input, and there must be far fewer products than the attacker has examples.

Any circuit can be written as some sum of products. Cut it into pieces and guess the values on the cut wires. Each piece checks its part of the guess, and the sum has one product of checks for each guess. A good cipher, unfortunately, has no narrow place to cut, so on a block of *n* bits the sum runs to nearly 2<sup>*n*</sup> products. That is far too many.

OpenAI's recent algorithm for satisfiability shows how to shorten the sum: have different products cut the circuit in different ways. In [our version of that method](../000075-pke-from-worst-case-mcsp/README.md), the sum for *r* rounds on *D* columns has roughly 2<sup>*rn*/√log *D*</sup> products, no matter how the S-boxes are chosen. The exponent rises with the number of rounds, but we can add columns to bring it down to as small a fraction of *n* as we like. So width can offset any number of rounds.

## Keeping S-box entries fresh, round after round

We spend most of our effort on the second ingredient, a form of circular security: a secret that stays hidden when it is encrypted under itself. In our case the secret is essentially a small part of the cipher's key. For each bit of the secret, the proof needs two strings: one for the bit's true value, which the holder of the secret can compute, and one for the other value, which must stay unpredictable to them.

Ciphertexts provide both. A person with part of the key can compute the ciphertext of any encryption that happens to stay on S-box entries they know. If an encryption strays to even one *fresh* entry, which nothing else has used, they cannot predict the ciphertext.

The proof moves through the cipher from one round to the next, and all the while it has to carry a huge pool of ciphertexts for later rounds. Between them, these would use every entry many times over, and nothing would be fresh. We chose to feed our S-boxes from two columns for just this reason. With half of the input coming from each column, we can picture the table as a square.

![The table of an S-box as a square. One column of the cipher selects a line, and another selects a position in the line. A few lines are known. The pool uses only the first position of each line, and the other entries are fresh.](figures/square.svg)

An encryption is admitted to the pool only if the second column has one fixed value. However many we admit, they all use the same position in each line and touch nothing else in the square. Three fixed columns in each round can between them serve as the second column for all the others, so they protect as many S-boxes as we need. Once again a wide array can support any number of rounds.

## How many rounds should we take?

Four rounds can be broken with linear algebra. For five, we do not know of an efficient attack within our limit on plaintexts, though an attacker who could choose them would break seven. The freedom to add rounds is valuable because the assumption is new. If someone breaks ten rounds, we can widen the array and take a thousand. Public-key encryption exists unless *every* number of rounds can be broken.

The number of rounds has no effect on the scheme itself. Adding rounds only gives the assumption more chances to be true. No number of rounds would help against an efficient algorithm for recognizing short sums of products, since all of these ciphers are such sums.

These constructions are never going to be run. For *r* rounds our proof needs more than 2<sup>*Cr*²</sup> columns, where the constant *C* exceeds 2^2^2^2^42000. AES has a narrow block and a short key, and the result tells us nothing about it.

## Where to read the proof and the attacks

We explain the proof and the attacks in Part I of [the paper](pke-from-many-sbox-rounds.pdf) and give the complete proof in Part II. The theorem and the attack on four rounds are also proved in Lean.
