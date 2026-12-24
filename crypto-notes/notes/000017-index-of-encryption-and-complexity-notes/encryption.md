# What public-key encryption needs

The designer of a block cipher aims for as little structure as possible. Public-key encryption has always seemed to demand the opposite: a hard problem with enough algebra for a trapdoor, or for two secrets that commute. That algebra is found in only a few problems, and it also offers an attacker something to work with.

**These notes show that the hard problem needs neither a trapdoor nor commuting secrets.** We build public-key cryptography from several problems that look as if they could give only secret-key cryptography. Treating a one-way function as a black box cannot accomplish this, as Impagliazzo and Rudich proved, so our proofs look inside. Most of the resulting schemes are much too big to run.

## Four notes to start with

**[Three XORs and an AND Gate](../000018-pke-from-three-xors/README.md) [000018] starts from a problem with no trapdoor.** Goldreich's function applies just those four gates to five bits of an *n*-bit secret to compute each output. We prove that public-key encryption exists if the function is hard for circuits to invert from, say, *n*<sup>1.1</sup> outputs. The scheme brings its own algebra and at no point evaluates the function. Our use of the function is confined to the security proof, which has been verified in Lean. The same construction gives [indistinguishability obfuscation from LPN alone](../000022-io-from-lpn/README.md) [000022], if low-noise LPN is subexponentially hard.

**[Walking Out of Minicrypt](../000019-walking-out-of-minicrypt/README.md) [000019] gets key agreement without commuting secrets.** You can scramble a random linear code by secretly permuting and rescaling its columns. The *code equivalence* problem is to undo the scramble. Two such scrambles do not commute, but two parties who pass scrambled codes back and forth many times can agree on a key anyway. Diffie–Hellman emerges as the special case that can finish in one step. Duong, Qiao and Zhang construct another exchange on equivalent codes, which relies on an assumption about the whole conversation.

**[Unconditional Fine-Grained Encryption](../000020-unconditional-pke/README.md) [000020] removes the need for any assumption,** but offers very little security. Breaking its scheme provably takes more logic gates than using it, because of a [lower bound](../000139-p-needs-superlinear-circuits/README.md) [000139] on the cost of moving data in a circuit. (Weis and others observed that a corresponding bound for exact computation follows from a theorem of OpenAI. The scheme needs one that also covers guessing.) The gap grows much too slowly to protect anything, and it vanishes on a computer with random-access memory.

**[ShannonKEM](../000021-shannonkem-from-random-codes/README.md) [000021] asks how little we can assume in a scheme that runs today.** The design is Alekhnovich's, from 2003, and it assumes only an ideal hash function and the hardness of decoding a random binary code, with no ring and no hidden code. We add a security proof tight enough to apply at the real parameters. A public key plus a ciphertext is 1.3 MB, about 800 times the figure for ML-KEM, or 2.9 MB if the proof is to match AES-128, up to small additive terms, against quantum as well as classical attackers.

## Can a block cipher give public keys?

In theory, the answer is yes for some ciphers. If a cipher on *n*-bit blocks manages to be very secure with depth O(log *n*) and not much more than *n* bits of round keys, it [can replace Goldreich's function](../000023-pke-from-shallow-ciphers/README.md) [000023]. But a cautious design with many more rounds falls outside the argument, as does a cipher of one fixed size such as AES. Even where the argument applies, its public keys are longer than could ever be written down. Building encryption of a usable size from a cipher alone is still an unsolved problem.

## More notes on schemes, reductions and barriers

You can read the front page of any note in a few minutes, independently of the rest, and learn exactly what is assumed. “Encryption” below always means public-key encryption. The schemes in the first group use an ideal hash function, and nearly all the others are theoretical.

### Schemes that have been run

- [EitherKEM](../000024-eitherkem-decoding-or-lwe/README.md) [000024], which adds LWE to ShannonKEM, is secure if either problem is hard.
- [Constant-noise LPN](../000025-kem-from-constant-noise-lpn/README.md) [000025] and a second decoding assumption jointly give key encapsulation in 18 MB.
- [eKEX](../000026-ekex-from-code-equivalence/README.md) [000026], a key exchange from another form of code equivalence, sends 321 GB. [A variant](../000027-ekex-against-memory-attackers/README.md) [000027] keeps the full strength of its proof against attackers with random-access memory.
- [eKEM](../000028-ekem-from-code-equivalence/README.md) [000028] is a different design, which takes 37 MB under a new and stronger version of that assumption.

### Sparse equations

Goldreich's function is related to a noisy problem called sparse LPN, in which each output is a sum of a few secret bits and is sometimes wrong.

- [Encryption from sparse LPN at constant noise](../000029-pke-from-noisy-3xor/README.md) [000029]
- [Leveled fully homomorphic encryption from sparse LPN at low noise](../000030-fhe-from-sparse-lpn/README.md) [000030]
- [Encryption from slightly fewer outputs than Three XORs needs](../000031-pke-from-near-linear-goldreich/README.md) [000031], at quasi-polynomial hardness, and from [linearly many](../000032-pke-from-linearly-many-equations/README.md) [000032] on a new assumption
- [Encryption from a weak obfuscator and a one-way function](../000033-pke-from-small-obfuscator/README.md) [000033], the last step of Three XORs. Polynomial security is enough; the route of Bitansky, Nishimaki, Passelègue and Wichs uses superpolynomial security
- [Three XORs from hardness against algorithms](../000034-pke-from-three-xors-uniform/README.md) [000034], instead of circuits
- [For these functions, one-way means pseudorandom](../000035-sparse-lpn-search-to-decision/README.md) [000035] with slightly fewer outputs, which sharpens a reduction of Applebaum's
- [A form of Goldreich's generator from sparse LPN at low noise](../000036-goldreich-from-sparse-lpn/README.md) [000036]
- [Expansion alone does not make sparse equations hard](../000037-dual-distance-not-sufficient/README.md) [000037], as Błasiok, Lou, Rosen and Sudan, and Hair and Sahai, also show for longer sums

### Ciphers and keyed functions

- Encryption from ciphers of low depth that [are very secure](../000023-pke-from-shallow-ciphers/README.md) [000023], [have random wiring](../000038-pke-from-spn-key-recovery/README.md) [000038] or [can encrypt their own key](../000039-pke-from-circular-shallow-cipher/README.md) [000039]
- Encryption from large secret S-boxes, [in CBC-MAC](../000040-pke-from-secret-sbox-cbc-mac/README.md) [000040] or [in any fixed number of rounds](../000041-pke-from-many-sbox-rounds/README.md) [000041]
- Encryption from two published keyed functions: [mod 2 / mod 3](../000042-pke-from-mod2-mod3-prf/README.md) [000042] and [variable-density LPN](../000043-pke-from-variable-density-lpn/README.md) [000043], whose designers, Boyle and coauthors, show this with one more assumption
- [A cipher whose security makes random codes hard to decode](../000044-decoding-hardness-from-a-cipher/README.md) [000044]
- [Encryption from white-box programs that tolerate leakage](../000045-pke-from-white-box-key-hiding/README.md) [000045]

### Code equivalence and other group actions

- [Recognizing equivalent codes is as hard as finding the equivalence](../000046-code-equivalence-search-to-decision/README.md) [000046], even with a test that only slightly beats chance on random codes. Mazumder, and Biasse, Micheli, Prada and Waitkevich, prove it for a test that is always right
- Key agreement from [any one hard code](../000047-key-agreement-from-any-code/README.md) [000047], and from [tensor isomorphism](../000048-key-agreement-from-tensor-isomorphism/README.md) [000048]
- [Over large fields, a form of code equivalence gives encryption](../000049-pke-from-code-equivalence/README.md) [000049]
- [Key agreement from a cipher whose keys compose like permutations](../000050-key-agreement-from-composable-keys/README.md) [000050]
- An action of the permutations gives classical key agreement [if it is exponentially hard for quantum computers](../000051-key-agreement-from-symmetric-actions/README.md) [000051], but as a black box, [classical hardness is not enough](../000052-one-way-actions-not-enough/README.md) [000052]. Morimae shows that ordinary quantum hardness is enough if ciphertexts may be quantum states

### LPN, decoding and LWE

Each of these three assumptions says that noisy linear equations are hard to solve.

- [Encryption from LPN with more noise than Alekhnovich's scheme allows](../000053-pke-from-lpn-beyond-alekhnovich/README.md) [000053], from polynomial hardness alone. Yu and Zhang reach constant noise from subexponential hardness
- Low-noise LPN alone gives [hard Nash equilibria](../000054-nash-hardness-from-lpn/README.md) [000054], and [obfuscation](../000022-io-from-lpn/README.md) [000022] if it is subexponentially hard
- Very noisy LWE is hard [if low-noise LPN is](../000055-lpn-to-lwe/README.md) [000055], or [if decoding is exponentially hard](../000056-decoding-to-lwe/README.md) [000056]
- [One very hard family of codes makes random codes hard](../000057-one-hard-code-suffices/README.md) [000057]
- [Constant-noise LPN is hard if MinRank with few unknowns is](../000058-minrank-to-lpn/README.md) [000058]
- From an attacker to a solver: [with one LWE instance](../000059-lwe-kem-from-one-instance/README.md) [000059], [with a quantum computer](../000060-quantum-decoding-search-to-decision/README.md) [000060] and [for low-noise ring-LPN](../000061-ring-lpn-search-to-decision/README.md) [000061]
- [Learning with rounding from LWE with uniform errors, for one more unknown](../000062-lwr-from-lwe/README.md) [000062], and [a toolkit of other reductions](../000063-lpn-lwe-reduction-toolkit/README.md) [000063] in Lean, nine of them versions of published results

### Other random problems

- [Key agreement from a strong form of the planted clique conjecture](../000064-key-agreement-from-planted-clique/README.md) [000064]
- Encryption from [planted XOR](../000065-pke-from-planted-xor/README.md) [000065], [number partitioning](../000066-pke-from-number-partitioning/README.md) [000066], [oil and vinegar](../000067-pke-from-oil-and-vinegar/README.md) [000067] and [plain MinRank at any rank](../000068-pke-from-plain-minrank/README.md) [000068]. At low rank, Chatterjee, Mu and Vasudevan, and Debris-Alazard, Gaborit, Neveu and Ruatta, have tighter proofs from MinRank

### Hard instances that nobody has to find

The users have no need to sample a hard problem when only the proof refers to it. That lets most of the notes in this group take advantage of worst-case hardness. They usually need the problem to be special or very hard, and none starts from P ≠ NP.

- Encryption from random errors on a worst-case [self-orthogonal code](../000069-lpn-from-worst-case-decoding/README.md) [000069] or [sparse matrix](../000070-pke-from-worst-case-sparse-lpn/README.md) [000070]. For codes, Aggarwal, Gupta, Nguyen, Tan and Vasudevan reach the same low noise from a pair of problems
- Encryption from worst-case [lattice decoding with a sublinear gap](../000071-pke-from-sublinear-gap-bdd/README.md) [000071], and from [code equivalence over enormous primes](../000072-pke-from-worst-case-equivalence/README.md) [000072]
- Encryption if [learning DNF takes circuits of quasi-polynomial size](../000073-pke-from-dnf-learning-hardness/README.md) [000073], if [dense random 3-SAT is hard to refute](../000074-pke-from-3sat-refutation/README.md) [000074], or if [circuits of linear size are hard to recognize](../000075-pke-from-worst-case-mcsp/README.md) [000075]
- Key agreement with a polynomial gap from [3SUM or shortest paths](../000076-merkle-puzzles-from-3sum-apsp/README.md) [000076], and from [finding triangles](../000077-key-agreement-from-triangle-detection/README.md) [000077]
- [Key agreement against logarithmic depth, from NC ≠ NC¹](../000078-key-agreement-against-log-depth/README.md) [000078]
- [A one-way function if weighted Max-Cut needs nearly exhaustive search](../000079-owf-from-worst-case-max-cut/README.md) [000079]
- [Shortening makes any huge balanced code random](../000080-shortened-codes-become-random/README.md) [000080]

### An ideal hash function alone

- [Merkle's quadratic gap survives quantum computers](../000081-quantum-secure-merkle-puzzles/README.md) [000081], with parties who run in nearly linear time. Bouaziz–Ermann proves the same gap in the number of hashes
- [An eavesdropper with little memory can be kept out much longer](../000082-key-agreement-vs-small-memory/README.md) [000082]
- Merkle's puzzles are [optimal for ideal ciphers too](../000083-merkle-optimal-ideal-cipher/README.md) [000083], and [their public key cannot be much shorter](../000084-merkle-public-key-near-optimal/README.md) [000084]
- The Impagliazzo–Rudich barrier holds with [garbled circuits](../000085-no-key-agreement-from-garbling/README.md) [000085], with [one quantum party](../000086-impagliazzo-rudich-one-quantum-party/README.md) [000086], and for [quantum encryption with a classical public key](../000087-pke-from-ro-needs-quantum-key/README.md) [000087]. Cases of these are also proved by Garg, Hajiabadi, Mahmoody and Mohammed (garbling, two messages), by Kitagawa, Nishimaki, Villányi and Yamakawa (one quantum party, a constant number of rounds), and by Cakan, Khurana and Tomer, and Cojocaru (a classical secret key)

### No assumption

- [Key agreement that takes 7% more gates to break than to run, at a concrete size](../000088-unconditional-key-agreement-concrete/README.md) [000088]
- [Encryption by and against circuits of constant depth](../000089-unconditional-pke-constant-depth/README.md) [000089]

### Choosing an assumption

- [Which public-key designs get broken](../000090-broken-pke-designs/README.md) [000090]
- [Would we see a break of decoding coming?](../000091-monotone-attacks-early-warning/README.md) [000091]
- [Why encryption from random codes is so large](../000092-alekhnovich-kem-size-lower-bound/README.md) [000092]
- [A proof of the regularity that estimates of algebraic attacks assume](../000093-no-early-degree-falls/README.md) [000093], to leading order, for heavily overdetermined random systems over F₂
