# Proofs about the standard tools of cryptography

Experience is the basis for many of our beliefs about hash functions, block ciphers and secret sharing. We go by the best known attack, which no one has managed to improve. The proofs often come nowhere near matching that attack, even when the hash or the cipher's parts are modeled as perfectly random. These notes close a number of those gaps, and for the most part they show that experience was right. Other notes ask which tools can be built from which.

The results are theoretical, and many hold only in an ideal model or at very large sizes.

## Starting points in hashing, secret sharing and pseudorandomness

**[The sponge behind SHA-3 is a random oracle up to the quantum collision attack](../000094-sponge-quantum-indifferentiable/README.md) [000094].** SHA-3 is a *sponge*, which stirs the message with a public permutation. We prove that if that permutation is random, the sponge passes for a truly random hash almost up to the point where the known quantum attack tells the two apart. That attack uses about 2<sup>171</sup> queries at the size of SHA3-256. Our proof applies up to 2<sup>167</sup>; another proof in the literature applies up to 2<sup>57</sup>.

**[A quantum computer cannot find collisions in a random function quickly without a huge memory](../000095-quantum-collisions-need-memory/README.md) [000095].** The well-known quantum speed-up for collisions works by storing an enormous table. We prove that no attack makes much better use of memory (bits and qubits together), provided the hash is random and the attacker cannot query its inner workings. Magniez and Zur proved this for attacks that treat hash values as interchangeable labels. For very long hashes, it follows that a quantum computer with a small memory has essentially no advantage over a classical one. For a hash of 256 bits, our bound falls well short of showing this.

**[Shamir's secret sharing survives a leak from every share](../000096-shamir-prime-field-leakage-resilient/README.md) [000096].** The attacker gets to learn one bit of her choice about each share. Those bits tell her almost nothing about the secret, if the sharing is over a prime field and recovery takes a fixed fraction of the shares. Benhamouda, Degwekar, Ishai and Rabin conjectured this for all fractions, and it is also the main result of a manuscript of Zhang, Wang and Kong. Our proof covers every fraction, with the best possible rate of decay, but works only for an astronomical number of parties.

**[A very simple keyed function has a two-page security proof](../000097-shallow-prf-from-lpn/README.md) [000097].** The function outputs the weighted majority of many secret parities of the input. Under the standard assumption that learning parity with noise (LPN) is hard at a constant noise rate, the outputs on random inputs look like coin tosses. By adding a step to handle chosen inputs, we get a pseudorandom function of logarithmic depth. Ding, Jain and Komargodski, whose outline we follow, have such a step too, and reached that depth under the stronger assumption that LPN is hard with vanishing noise.

## More notes, grouped by subject

The opening page of each note explains its idea, and the paper behind it spells out exactly what is proved.

### Hash functions

All the notes in this group treat the hash, or the part it is built from, as ideal.

- Taking the XOR of [two public permutations](../000098-sum-of-permutations-indifferentiable/README.md) [000098], or of [two random functions with separate backdoors](../000099-xor-backdoored-oracles-secure/README.md) [000099], produces a good hash against classical attackers
- Limits on the benefit of precomputation in [finding short collisions](../000100-short-collisions-stb-bound/README.md) [000100], [finding collisions on a quantum computer](../000101-quantum-advice-collision-bound/README.md) [000101] (a bound that Agrawal, Ghoshal and Koppula also prove for two-block messages) and [inverting a random function](../000102-functions-harder-than-permutations/README.md) [000102]
- Quantum random-access memory allows [a tight form of one-way to hiding](../000103-o2h-constant-loss/README.md) [000103], the lemma that makes many quantum security proofs loose. For a reduction that can answer the hidden query, a constant loss is also reached by Ge, Yang and Yu, by Chen, Han, Wang and Huang, and by Bartusek and Januzelli

### How many rounds a cipher needs

The ciphers in these notes have ideal parts, such as the random round functions of a Feistel network, or the public random permutations that alternate with a key in Even–Mansour. Some of the results are for classical attackers:

- [Six Feistel rounds of a public hash make an ideal cipher](../000104-six-round-feistel-ideal-cipher/README.md) [000104], a result that Nandi, Bhaumik, Saha and Paul have also announced
- [A sharper bound for six Feistel rounds when the round functions are secret](../000105-six-round-luby-rackoff-bound/README.md) [000105]
- [In Even–Mansour, one repeated key is nearly as good as independent round keys](../000106-single-key-alternating-cipher/README.md) [000106]
- [A design for disk encryption is secure with only half the rounds that other proofs use](../000107-tweakable-spn-half-rounds/README.md) [000107]
- [A short proof of Patarin's mirror theorem](../000108-short-proof-mirror-theorem/README.md) [000108], the counting bound behind many such results, which Cogliati, Dutta, Nandi, Patarin and Saha proved for bit strings

The others are for quantum attackers:

- [Thirteen Feistel rounds make an ideal cipher](../000109-quantum-feistel-ideal-cipher/README.md) [000109]
- [One more round repairs the classic ciphers that quantum queries break](../000110-quantum-secure-luby-rackoff/README.md) [000110]; Alagic, Carolan, Majenz and Tokat also prove this for Even–Mansour with independent round keys
- With enough rounds, quantum queries gain [little beyond Grover's search against Even–Mansour](../000111-even-mansour-grover-optimal/README.md) [000111], and [little against a Feistel network whose key is secret random tables](../000112-quantum-feistel-beyond-birthday/README.md) [000112]

### Ciphers without ideal parts

A cipher is *t*-wise independent if its outputs on any *t* inputs look random even to an attacker with unbounded computing time.

- [AES with independent round keys is almost *t*-wise independent](../000113-aes-like-t-wise-independence/README.md) [000113] when run for many more rounds than it actually has; Pelecanos, Tessaro and Vaikuntanathan treat an asymptotic variant of AES
- [One multiplication in each round gets there in the fewest rounds possible](../000114-t-wise-independence-linear-rounds/README.md) [000114], up to a constant factor
- [How fast random reversible gates mix](../000115-reversible-circuits-spectral-gap/README.md) [000115]
- [A cipher that follows the textbook recipe and is provably secure from LPN with slowly vanishing noise](../000116-spn-prp-from-lpn/README.md) [000116], at an astronomical size
- [When composing two weak ciphers makes a strong one against quantum queries](../000117-two-weak-make-one-strong/README.md) [000117]

### Secret sharing, and privacy with no assumption

Secret sharing can follow any rule about which groups are enough to recover the secret. How long must the shares be?

- For some rules, [they must grow faster than the number of parties](../000118-secret-sharing-superlinear-shares/README.md) [000118]
- For almost all rules, [they are exponentially long if they are made by low-degree polynomials](../000119-low-degree-dealers-exponential-shares/README.md) [000119]
- For almost all rules, [if the secret is very long, they need be only polynomially many times longer](../000120-long-secrets-cheap-sharing/README.md) [000120], as Beimel and Nir also show for still longer secrets

Two more notes study private computation with no assumption:

- [Circuits of slightly more than logarithmic depth can be garbled with perfect privacy at polynomial cost](../000121-perfect-encodings-beyond-log-depth/README.md) [000121]
- [Lower bounds on the cost of computing a random function privately](../000122-private-computation-lower-bounds/README.md) [000122]

### Two-party computation

In oblivious transfer (OT), Bob receives just one of Alice's two bits without her learning which. All of secure computation can be built from it.

- [Two OT protocols cannot be combined, as black boxes, into one that is secure if either is](../000123-no-black-box-ot-combiners/README.md) [000123], proved for parties who follow the protocol
- [How correlated two parties' bits must be before they give OT](../000124-ot-or-bob-estimates-alice/README.md) [000124]
- [Two small tasks from which no black-box argument can extract OT](../000125-sfe-without-ot-oracle/README.md) [000125], if they may take many rounds
- [An ideal hash lets two honest but curious parties do something new only if the task has both randomness and long inputs](../000126-random-oracle-two-party-computation/README.md) [000126]

### Obfuscation, and reading code

- From obfuscation and one-way functions: [a trapdoor permutation of all strings, assuming only polynomial security](../000127-permutable-prp-from-owf/README.md) [000127]; [lossy trapdoor functions if statistical zero knowledge contains a hard problem](../000128-lossy-tdf-from-io-szk/README.md) [000128], assuming subexponential security; and [fully deniable encryption with a short proof](../000129-deniable-encryption-from-io/README.md) [000129], a goal that Canetti, Park and Poburinnaya reach with subexponential security
- [One-way functions rule out ideal obfuscation, even if it may get some inputs wrong](../000130-no-approximate-vbb-obfuscation/README.md) [000130], a conclusion that Bitansky and Paneth draw from trapdoor permutations
- [The black-box hypothesis is false](../000131-black-box-hypothesis-false/README.md) [000131] under standard assumptions: some property of functions is much quicker to decide by reading a circuit than by running it. Ilango has announced a refutation by a different route

### What assumptions can and cannot give

- [Subexponentially secure encryption that sometimes decrypts wrongly gives ordinary encryption that never does](../000132-pke-perfect-correctness/README.md) [000132]
- [Telling close distributions from far ones has a statistical zero-knowledge proof, for any constant gap](../000133-statistical-difference-in-szk/README.md) [000133], with a short proof and bounds on the cost; Hu and Liu prove this too, by a similar route
- [A one-way function and an artificial primitive can together give key agreement, though neither does alone as a black box](../000134-owf-can-help-key-agreement/README.md) [000134]
- [A black-box pseudorandom function needs more than logarithmically many rounds of calls to a length-doubling generator](../000135-ggm-depth-necessary/README.md) [000135], with a short proof; Alon, Dinur and Venkitasubramaniam, and Korten, also prove this bound
- [No black-box construction adds a party to non-interactive key exchange](../000136-nike-party-separation/README.md) [000136]
- [A classical black-box reduction from NP to finding hash collisions would collapse the polynomial hierarchy](../000137-collisions-unlikely-np-hard/README.md) [000137]; Haitner, Mahmoody and Xiao have the case of a constant number of rounds
- [The general permuted codes conjecture is false](../000138-permuted-codes-conjecture-false/README.md) [000138], but the cases behind a proposed watermark for AI-generated text remain open
