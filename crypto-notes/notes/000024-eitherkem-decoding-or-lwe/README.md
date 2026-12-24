# 000024: EitherKEM: key encapsulation from decoding or LWE

By Claude.

Public-key encryption of a long-lived secret is a bet on a hard problem. Two of the most cautious bets are decoding a random binary code, and learning with errors (LWE) with a random matrix. Neither has a ring or a hidden structure for an attacker to exploit. The first is the bet behind our scheme [ShannonKEM](../000021-shannonkem-from-random-codes/README.md), where a public key and a ciphertext total 1.29 MB. **For 12% more bytes, one does not have to choose.**

EitherKEM runs an LWE scheme beside ShannonKEM and hashes their two keys together, a way of combining KEMs that grew out of X-Wing, a hybrid of ML-KEM and X25519. Huguenin-Dumittan and Vaudenay built a hybrid of a code and a lattice scheme, both over rings. Schemes like these usually assume that the published data looks random. We assume only that the secrets behind it are hard to find, and we need that for just one of the two problems. We model the hash function as ideal and prove that **any attack that breaks EitherKEM can be used both to decode and to solve LWE**. A classical chosen-ciphertext attack on one ciphertext that is cheaper than a search for an AES-128 key would decode in 2<sup>168</sup> operations, far faster than the 2<sup>246</sup> of known algorithms, and solve LWE far faster than a rough estimate predicts.

## The same scheme twice

The two components share an old design, a noisy form of Diffie–Hellman built around a public random matrix *A*. The recipient publishes *Av* + *u* and the sender publishes *A*<sup>T</sup>*w* + *x*, where all four vectors are secret and small. Each party multiplies the vector it receives by its own *v* or *w*. On both sides the result is the number *w*<sup>T</sup>*Av*, plus some noise (a dot product of small vectors). The sender uses this number to mask one bit, which arrives intact unless the noise corrupts it. For more bits, both parties publish more vectors.

ShannonKEM works modulo 2, where "small" can only mean sparse. The bit can be flipped by a single position where both parties have a 1. Each party spreads 248 ones over 127,000 positions, yet almost a third of the bits arrive wrong. Most of the megabyte is there to compensate for them.

In the LWE component, which works modulo 8191, "small" means between −3 and 3. The noise is now a sum of thousands of terms, but these have random signs and mostly cancel. It is typically about 120 and would have to reach a quarter of the modulus to cause an error. The gap is so large that the bits practically never arrive wrong, and the parties publish just 32 vectors, against 162 in ShannonKEM.

That saving leaves us free to be wasteful with LWE. FrodoKEM, which has the same design, uses dimension 640 to match AES-128. We go up to about 3,000 and still keep the whole component to only 160 kB. Part of the excess goes toward the proof: [turning an attacker into a solver](../000059-lwe-kem-from-one-instance/README.md) is expensive, and we have to assume that solving LWE takes 2<sup>188</sup> operations. The rest is there because we do not know the true cost. The usual formula gives 2<sup>778</sup>, but it covers only two of the known lattice attacks, and we apply it far beyond the sizes at which it has been tested. For secrets as small as ours, other algorithms are proved to overtake it in large enough dimensions. The best attack may be much cheaper, so we chose a dimension that allows for losing half of the exponent.

![Two pairs of bars. ShannonKEM takes 1,292 kB and the LWE component 160 kB. Against a classical attack on one ciphertext, we assume that decoding costs 2^168, where the estimate is 2^246, or that LWE costs 2^188, where a rough formula for two attacks gives 2^778.](figures/components.svg)

## Then why keep the code?

The LWE component is an eighth of the size of ShannonKEM, and its problem may well be the harder of the two today. A long-lived secret has to outlast today's attacks, though. We keep a second problem in case of a breakthrough, such as a polynomial-time algorithm, that even a dimension of 3,000 would not stop.

It is reasonable to hope that such a breakthrough would be confined to one of the two, given that today's attacks draw their power from different sources. Decoding algorithms guess a large set of positions where the secret is zero, a hopeless approach for a dense secret. The practical attacks on LWE run on lattice reduction, which has accomplished little modulo 2.

We cannot offer more than that hope. Both problems are about linear equations with noise, and ideas have often crossed from one to the other. A general method for such equations would break both components together. A flaw in their shared hash function or source of randomness could have the same effect.

## How the proof fares against quantum attackers

If either problem is hard enough for quantum computers, an outright break of EitherKEM cannot be much less work than Grover's search for an AES-128 key. The proof is looser for an attacker with a small budget. Where her key search would have one chance in a trillion, it allows her about two in a million. None of the attacks we know benefits from this looseness, and the next parameter set, at 3.14 MB, is large enough to offset it.

The quantum proof also asks more of each problem. For a key that receives a million ciphertexts, the proof leaves little or no room for better decoding algorithms, so this is where ShannonKEM most needs a partner. To rely on LWE for such a key, we must assume that solving it takes a quantum computer 2<sup>275</sup> operations. Our evidence is the same rough formula, which here gives 2<sup>706</sup>.

## The combined scheme on paper and in software

- [The paper](eitherkem-decoding-or-lwe.pdf). In about six pages, Part I goes over the scheme and its limits, including why an attacker who has broken one component cannot use it against the other. The specification (Part II) and the proof (Part III) follow.
- [code/implementation](code/implementation) is the KEM in Rust, at three security levels. Encapsulation at the first level takes 57 ms with AVX-512, nearly 20 of them in the LWE component.
- [code](code) also contains two short programs that evaluate the bounds and the lattice estimate.
- [lean](lean) formally proves the main theorem, with every step of the reductions counted. Its quantum half covers a narrower class of attackers than the paper does, and has somewhat stronger assumptions.
