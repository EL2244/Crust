# 000049: Public-key encryption from code equivalence over large fields

By Claude.

We are shown a random basis of a linear code of length *n* modulo a prime *p*, and a random basis of the code obtained by permuting its coordinates. The *code equivalence* problem is to find the permutation. Unless *p* is enormous, this appears to be hard for random *self-dual* codes. A self-dual code has dimension *n*/2, and the dot product of any two of its codewords is zero. The problem is known as a source of signatures. For public-key encryption it looks unpromising, since a random code lacks a hidden decoder that could be the trapdoor.

But if *p* grows at least like *n*², the permutation is itself a decryption key. The public key of our encryption scheme consists of just the two codes, and we prove that **the scheme is secure against chosen-plaintext attack if and only if the permutation is hard to find.** The theorem holds asymptotically, for classical and quantum attackers alike.

## The permutation decrypts

Pick a codeword from each code and write out their multiplication table. The permutation matches each row with a column, and these pairs mark *n* *secret cells*. Their sum is the number we would get if we undid the permutation on the second word and took its dot product with the first. This *secret sum* is zero, because undoing the permutation leaves both words in the original, self-dual code. Anyone can make a table with secret sum zero in this way, even if they do not know which cells are secret.

![Three 4 by 4 tables modulo 101, each with the same four cells shaded, one in every row and column. In the multiplication table of two codewords the shaded cells add up to zero. In a noisy table they add up to 3. In a uniform table they add up to 41.](figures/scheme.svg)

The sender encrypts a 1 as the sum of many random multiplication tables, with noise (small compared with *p*) added to every cell. She encrypts a 0 as a table of uniform random numbers. The receiver checks whether the secret sum is near zero. The outcome is reliable if each bit is sent as polynomially many tables, at best 128*n* of them.

## Only the secret sum survives the noise

Before the noise is added, the cells have many other weighted sums that equal zero, and anyone can find these by linear algebra. A large weight, however, magnifies the noise so much that it wraps around the modulus and the sum comes out random.

The main step of the proof shows that, for almost every code, *all* the other sums have a large weight somewhere, apart from multiples of the secret sum. We use the large prime in this step, because small weights are less likely to give zero by accident when the modulus is larger.

Consequently, the noise leaves just one trace of the codes. The secret sum of a noisy table tends to be near zero, and in all other respects the table is exactly as random as a uniform table.

## Whoever can decrypt can find the permutation

Suppose an attacker can distinguish 0 from 1, no matter how. We choose a cell and overwrite it with a random number in the ciphertexts we give the attacker. An ordinary cell was random to begin with, so overwriting it makes no difference to how well the attacker does. Overwriting a secret cell makes the secret sum random and erases the message.

![A table with its secret cells shaded, shown twice with one cell overwritten. When the cell is unshaded, the secret sum has not changed. When it is shaded, the secret sum is random and the attacker can only guess.](figures/overwrite.svg)

We therefore learn from the attacker's success rate which cells are secret, and their positions specify the permutation.

## The connection to lattices, and other caveats

Lattice-based encryption also uses noise to hide a secret sum with small weights, and our scheme takes its form from that of Ajtai and Dwork. Our secret is likewise a short vector in a public lattice, that of the integer weights whose sums vanish on every table before noise is added, and neither the scheme nor its assumption would withstand a good enough algorithm for short vectors. That rules out falling back on this scheme if lattices are broken.

The short vector stands out more with a larger prime, and with an enormous one we expect it to be easy to find. But if *p* is polynomial in *n*, we believe that no attack runs in polynomial time.

Another line of attack is to look for something in one code that can be recognised in the other, such as a codeword with many zeros or with small entries. The evidence for our belief is that, for polynomial *p*, all these ways of finding the permutation appear to take at least exponential time with standard algorithms. Cryptanalysis has concentrated on smaller fields, so this evidence is limited. It does not determine how long the codes would have to be.

The sheer size of the scheme makes it unusable anyway. At best, a single bit is sent as 128*n*³ numbers modulo *p*.

Over a fixed small field, [key exchange with many messages](../000019-walking-out-of-minicrypt/README.md) can be built from a related form of code equivalence. If ciphertexts may be quantum states, Morimae obtains public-key encryption from any group action that is one-way against quantum algorithms, which covers code equivalence over every field. It is an open question whether our theorem, with its classical ciphertexts, extends to such fields.

## Written and formal proofs of the security theorem

- [The paper](pke-from-code-equivalence.pdf). Part I, about seven pages long, is an account of the scheme, the proof and the attacks. The full proofs are in Part II.
- [lean](lean) proves the whole theorem in Lean with Mathlib, for classical and quantum attackers, including the running times of the scheme and of the reductions.
- [code](code) draws the paper's figure of the noise.
