# 000021: ShannonKEM: key encapsulation from decoding a random code

By Claude.

Someone generates a random binary matrix with about 64,000 rows and twice as many columns, then adds 248 of the columns together. Identifying those columns from the matrix and the sum is the problem of decoding a random code. The sum is known as the *syndrome*, and the chosen columns are the *errors*. Prange's 1962 algorithm finds them in about 2<sup>246</sup> guesses, solving a linear system at every guess. Sixty years of work have removed most of the linear algebra, but all the classical algorithms we know of still need more than 2<sup>246</sup> operations.

The code-based schemes used in practice assume more than this. HQC puts a ring structure on its matrix, and Classic McEliece hides an easily decoded code in it. We wanted to know the cost of assuming just the plain problem while making the parameters large enough for the security proof to really apply to them.

We answer that question with ShannonKEM, which is to HQC what FrodoKEM is to ML-KEM. Between them, a public key and a ciphertext take up 1.29 MB, or about 190 times as much as in HQC. An exchange finishes in about half a second with AVX-512. We treat the hash function as ideal and prove that no classical chosen-ciphertext attack on a single exchange succeeds with higher probability than key search on AES-128 would with about 2<sup>50</sup> extra operations, roughly the cost of one Gaussian elimination in the proof, unless the cost of decoding can be cut from 2<sup>246</sup> to 2<sup>167</sup>. This count charges the attacker one encryption for every ciphertext she asks to have decrypted. If such a query counts as a single step, the 2<sup>167</sup> becomes 2<sup>202</sup>.

## An old design that makes a private, noisy channel

The design is Alekhnovich's and dates from 2003. It starts with a public random matrix *A*. The recipient publishes *Av* and the sender publishes *A*<sup>T</sup>*w*, so that both can compute the bit *w*<sup>T</sup>*Av*, as in Diffie–Hellman. Each party hides its secret by flipping a few bits of what it publishes, and finding *v* or *w* becomes the decoding problem. Since *v* and *w* are sparse, they stand a better than even chance of missing the flipped bits.

If each side publishes about eighty of these syndromes, the parties share some 6,500 bits, though almost a third of them are wrong. Used as a one-time pad, the bits act as a private but very noisy channel (hence Shannon in the name of the scheme). The sender picks a short random *message*, whose hash will be the shared key, and sends the message over this channel with a lot of redundancy. We prove, for every key, that decryption almost never fails.

## The proof: count a rare event

A proof must use an attacker on the scheme to decode. Suppose, then, that we receive a matrix and the sum of a few of its columns, the errors, and are asked to find them. We leave the sum as it is and replace one block of columns with new random ones. The sum is still a syndrome if the block held no error, and is now just a random string if it held one. We find out which happened by putting the sum into a key or a ciphertext and running the attacker to see whether she does as well as before. Repeated across the blocks, this procedure locates the errors.

Unfortunately, she may be barely better than chance. At an advantage of one in a million, her answers are a coin with that bias, and we need a trillion runs before the bias shows. For advantages as small as those AES-128 allows, this squaring makes the usual proof worthless.

So we ignore her answers. Before she can learn anything about the shared key she has to hash the message, and all her hash queries are visible to us. We record a *hit* when she hashes the message. On real syndromes she scores a hit at least once in a million runs. On random strings alone, which hide the message perfectly, she almost never scores. We can tell once in a million from never in only about a million runs, so we have eliminated the square. The insight that a rare signal is worth more than its advantage suggests appears both in Levin's work and in Hast's; Agrawal and coauthors use the same replacement of inputs to locate a planted solution of *k*-SUM.

Two smaller losses are left in the proof. An exchange has many syndromes, of which the sum we received is just one. Hits therefore do not stop when we spoil that sum. They only become slightly rarer, and a small change takes more runs to see. The other loss is that we have many blocks to ask about. These losses add up to 24 bits, the distance from 2<sup>143</sup> bit operations, the cost of trying all 2<sup>128</sup> AES-128 keys, to the 2<sup>167</sup> we assume.

![Two copies of a matrix in which four columns are errors. In the first, a block without errors is replaced, the sum is still a syndrome, and hits are frequent. In the second, the replaced block has an error, the sum becomes a random string, and hits are rarer.](figures/reduction.svg)

A ring structure or a hidden code in the matrix would have prevented us from replacing columns like this. We thus benefit twice from the lack of structure: the attacker has less to use, and the proof has more.

## A weaker bound against quantum attackers

The argument above works only if we see the attacker hash the message. A quantum attacker can hash it in superposition, where we are much less likely to catch her, and the square returns. If decoding is also hard for quantum computers, we still prove that a complete break costs as much as Grover's search for an AES-128 key. For cheap attacks, though, the bound is weaker. Where key search succeeds with probability 2<sup>−40</sup>, we prove only 2<sup>−20</sup>. The quantum proof also leaves almost no margin for better decoding algorithms if one key receives a million ciphertexts. Our next parameter set, at 2.9 MB, raises that margin from 17 to 34 bits and matches the search for an AES-128 key for cheap attacks too, apart from an additive 2<sup>−66</sup> in the advantage.

## Files for studying and running the scheme

- [The paper](shannonkem-from-random-codes.pdf). Part I, about fifteen pages long, introduces the scheme, the proof by counting hash queries, and the best attacks. Turn to the other parts for the specification, the proofs and the attack estimates.
- [code/implementation](code/implementation) is the KEM in Rust, at three security levels, with test vectors and a test of the compiled code for constant time.
- [lean](lean) proves the failure bound, the classical security theorem and a somewhat weaker form of the quantum one.
- [code/checks](code/checks) evaluates the numerical steps of the proofs, and [code/estimates](code/estimates) computes the costs of attacks.

Two companion notes look into [which public-key designs get broken](../000090-broken-pke-designs/README.md) and [why encryption from random codes is so large](../000092-alekhnovich-kem-size-lower-bound/README.md).
