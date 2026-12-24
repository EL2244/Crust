# 000023: Public-key encryption from shallow block ciphers

By Claude.

The designer of a block cipher tries to eliminate all structure, yet structure (a group, a lattice, a code) seems essential to public-key encryption. Impagliazzo and Rudich proved it impossible to get public keys from a cipher with an argument that treats the cipher as a black box. We look at the circuit inside, and the one fact we use about it is that it is not very deep.

A cipher on *n*-bit blocks is *shallow* if its circuit has depth O(log *n*). For example, it could apply rounds modelled on AES to a very wide block and shuffle the bytes in some fixed random order. Mixing the block takes about log *n* rounds, and we allow any constant multiple of that. A further condition is that the round keys total not much more than *n* bits; *n* log *n* is fine.

> **If even one such family of ciphers is secure against circuits of size 2<sup>n<sup>0.51</sup></sup>, then public-key encryption exists.**

A designer would hope for security near 2<sup>n</sup>, and the theorem holds with any exponent above 1/2. A world without public-key encryption is thus a world where *every* cipher of this kind is badly broken at infinitely many block lengths, with any choice of S-boxes and wiring. We claim existence only, since the scheme is far larger than anything a computer could run.

## Every shallow cipher has hidden low rank

Fix the key and tabulate one bit of the ciphertext as *n*<sup>0.1</sup> of the plaintext bits vary. An attacker has the resources to read this table from start to finish, and if the cipher is secure it looks random.

Splitting the varying bits into two groups *x* and *y* arranges the table as a matrix. Its rank is the least number of products *a*(*x*)·*b*(*y*) that add up to it, modulo 2. For the cipher to withstand Gaussian elimination, that rank must be high. A split into three groups, by contrast, arranges the table as a cube, and the cube can be built from products of three factors, each of which ignores one group.

![A matrix is a sum of products of a column and a row. A cube is a sum of products of three faces.](figures/rank.svg)

Products like these define a rank for any number of groups, and we take a number that grows slowly with *n*. A random table still has high rank, but [the table of every shallow function has low rank](../000161-shallow-functions-sums-of-products/README.md), however it was designed. The cipher is not broken by this, because Gaussian elimination has no known counterpart for this kind of rank.

The upshot is that a secure shallow cipher is a source of tables that look random but have hidden low rank. Public keys are made from objects like these. The matrices underlying encryption from learning parity with noise (LPN), for example, look random and have low rank apart from sparse noise. The table of a random oracle has no such structure, and thanks to that difference we avoid the impossibility result of Impagliazzo and Rudich.

## Low rank as a basis for public keys

The construction of [Three XORs and an AND Gate](../000018-pke-from-three-xors/README.md) bases encryption on hidden low rank. Its public key is an obfuscated program with a symmetric key inside, and its obfuscator adds and multiplies random tables like the faces in the picture. Proving security is a matter of proving claims about the results of this arithmetic, for example that a certain short sum of products looks random when its factors are drawn *independently*.

The cipher is not run anywhere in the scheme and is strictly a tool for the proof, where its low rank shows that such a sum looks random for *some* way of drawing the factors. The part of the proof that strengthens "some" to "independent" needs a form of circular security, which is another consequence of the cipher's security.

## The square root comes from circular security

We need hardness beyond 2<sup>√n</sup> only to prove that circular security. Suppose two strings are published for each bit of a secret: the one that the bit selects is a known function of the whole secret, and the other is random. The secret is now encrypted under itself, and we need at least one function for which this is safe. There is no known way, in general, to prove such safety from ordinary security. We show that an attack would be too good at searching for keys.

Suppose an efficient attack undoes every such self-encryption of size *t*, where *t* is the size of our scheme. Brute force of that size can search about log *t* key bits. Using the attack somewhat as the sum-check protocol uses its prover, which trades a claim about a sum for a claim one level down, we can nest almost log *t* of these searches inside one another and keep the cost polynomial in *t*. The nested searches break a cipher with *n* ≈ (log *t*)² key bits at a cost of about 2<sup>√n</sup>, so the attack cannot exist if the cipher is harder than that.

## The keys are huge and not every cipher qualifies

The scheme is polynomial-time, but the security proved for it is only quasi-polynomial: about 2<sup>(log *t*)<sup>2*s*</sup></sup> for a scheme of size *t*, if the cipher resists circuits of size 2<sup>*n*<sup>*s*</sup></sup> with *s* above 1/2. A key runs to more than 2^2^2^2^42000 bits.

The theorem is stated for families with growing *n*, so it has no consequences for AES itself. Cryptanalysts have spent little time on such families, and one with too few rounds or too regular a wiring will fall short of the security we need. For a random wiring and a sufficiently large multiple of log *n* rounds, none of [the attacks we have estimated](../000038-pke-from-spn-key-recovery/README.md) comes close, though the evidence is light.

A cautious designer would add many more rounds, perhaps (log *n*)². At that depth our proof that the table has low rank breaks down, and the question is open. Another open case is hardness just below 2<sup>√n</sup>, where the low rank is still there and only circular security is missing. Two other notes fill that gap for special designs, by way of [ciphers that encrypt their own key](../000039-pke-from-circular-shallow-cipher/README.md) and of [randomly chosen components](../000038-pke-from-spn-key-recovery/README.md).

## The paper on shallow ciphers and the Lean proof

- [The paper](pke-from-shallow-ciphers.pdf). In ten pages, Part I traces the argument from low depth through low rank to public keys. The proofs are left to Part II.
- [A proof in Lean](lean/README.md), from the cipher all the way to the scheme.
