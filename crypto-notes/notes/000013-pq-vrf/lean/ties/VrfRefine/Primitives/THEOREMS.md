# Theorems of this folder

Design or topic: The shared primitives: SHAKE, AES, binary fields and Ascon.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`shake_refines`](Main.lean#L10) | [`Shake`](Statement.lean#L25) | The permutation is Keccak-f[1600], and any sequence of absorbs, clones and reads gives SHAKE128 or SHAKE256 of the bytes absorbed. | 796 |
| [`shake8_refines`](Main.lean#L11) | [`Shake8`](Statement.lean#L52) | Over any implementation of the permutation on eight states, and the portable one is such, the eight streams are SHAKE128 of their inputs. | 852 |
| [`aes_refines`](Main.lean#L12) | [`Aes`](Statement.lean#L93) | Over any implementation of the rounds, and the portable one is such, the round keys and encryption give AES-128 and AES-256, and the calls with counters give the encryptions of nonce XOR i. | 960 |
| [`aes_vectors`](Main.lean#L13) | [`AesVectors`](Statement.lean#L107) | AES on blocks of 128 bits gives the examples of FIPS 197, Appendix C.1 and C.3. | 168 |
| [`field_refines`](Main.lean#L14) | [`Field`](Statement.lean#L120) | The carry-less product is the product of polynomials, and products and sums of products are those of GF(2^128). | 217 |
| [`ascon_refines`](Main.lean#L15) | [`Ascon`](Statement.lean#L156) | Over any lawful lane the layers and rounds are Ascon's in the form with χ, words are a lawful lane, and on words the last rounds are Ascon-p of SP 800-232 and each direction undoes the other. | 501 |
| [`ascon_vector`](Main.lean#L16) | [`AsconVector`](Statement.lean#L172) | Twelve rounds of the code give the initial state of Ascon-Hash256. | 215 |
| [`constants_fixed`](Main.lean#L17) | [`Constants`](Statement.lean#L179) | The public constants are eight streams, eight blocks, twelve rounds and Ascon's rotations as numbers below 64. | 27 |
| [`sizes_refused`](Main.lean#L18) | [`Refuses`](Statement.lean#L186) | Each call with a limit on sizes panics beyond it. | 894 |
| [`clones_copy`](Main.lean#L19) | [`Clones`](Statement.lean#L197) | The derived clones copy where the clone of an entry does, as those of u128 and u64 do. | 54 |
| [`idle_breaks`](Witness.lean#L10) | [`Permutes`](Statement.lean#L44) | An implementation that leaves the states, the blocks or the lanes as they are breaks the laws. | 736 |
| [`wires_lawful`](Witness.lean#L31) | [`Lawful`](Statement.lean#L132) | Lanes of 64 elements of any commutative ring obey the laws. | 26 |
| [`zero_clone_breaks`](Witness.lean#L37) |  | Over a clone of words that gives zero, the clone of a state is zero. | 14 |
| [`empty_digest`](Witness.lean#L48) |  | The code gives the first bytes of SHAKE128 of the empty string. | 406 |
