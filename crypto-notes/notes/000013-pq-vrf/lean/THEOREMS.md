# Index of theorems

Each folder below has its own index, in which each row is a theorem that `check.sh` checks: a link to the theorem, a link to the definition that its claim names (none if the theorem states the claim in place), one sentence, and the number of lines of definitions that its statement reaches, doc comments included. Those are the lines to read in order to know what the theorem says.

A full name in a sentence is a name in Lean, and its namespace need not be the path of its file. The files TOPS.txt give the module of each listed theorem.

*Parts* counts the files TOPS.txt under a folder, each of which has a table of its own. A large index leads to one for each subfolder.

| Folder | Design or topic | Theorems | Parts |
|-|-|-|-|
| [`Vrf/Aborts`](Vrf/Aborts/THEOREMS.md) | Fiat-Shamir with aborts | 4 | 1 |
| [`Vrf/Combiner`](Vrf/Combiner/THEOREMS.md) | Hedging with ECVRF (d-hybrid) | 9 | 1 |
| [`Vrf/Core`](Vrf/Core/THEOREMS.md) | Games and laws that all designs share | 70 | 1 |
| [`Vrf/Hash/Audit`](Vrf/Hash/Audit/THEOREMS.md) | The audited table and the deadline | 31 | 1 |
| [`Vrf/Hash/Bias`](Vrf/Hash/Bias/THEOREMS.md) | Bias of hash-based tables | 10 | 1 |
| [`Vrf/Hash/ChainTree`](Vrf/Hash/ChainTree/THEOREMS.md) | The chain tree and the Merkle table: correctness and uniqueness | 9 | 1 |
| [`Vrf/Hash/Clock`](Vrf/Hash/Clock/THEOREMS.md) | Forward-secure signing keys on a clock | 24 | 1 |
| [`Vrf/Hash/Delay`](Vrf/Hash/Delay/THEOREMS.md) | Programming the oracle late | 9 | 1 |
| [`Vrf/Hash/Graph`](Vrf/Hash/Graph/THEOREMS.md) | Lower bounds for graphs of hashes | 18 | 1 |
| [`Vrf/Hash/KeyGen`](Vrf/Hash/KeyGen/THEOREMS.md) | Key generation bounds the number of outputs | 24 | 1 |
| [`Vrf/Hash/Lms`](Vrf/Hash/Lms/THEOREMS.md) | The indexed VRF inside a signature of LMS | 7 | 1 |
| [`Vrf/Hash/Lottery`](Vrf/Hash/Lottery/THEOREMS.md) | The spend-on-win lottery (d-hash, Theorem 3) | 24 | 1 |
| [`Vrf/Hash/OneInput`](Vrf/Hash/OneInput/THEOREMS.md) | The one-input VRF | 11 | 1 |
| [`Vrf/Hash/Secrecy`](Vrf/Hash/Secrecy/THEOREMS.md) | Pseudorandomness of the Merkle table and chain tree | 11 | 1 |
| [`Vrf/Hash/SelfSalt`](Vrf/Hash/SelfSalt/THEOREMS.md) | The self-salting chain | 37 | 1 |
| [`Vrf/Hash/Signed`](Vrf/Hash/Signed/THEOREMS.md) | The lottery beside clocked signing keys (d-hash, the signed lottery of 514 B) | 9 | 1 |
| [`Vrf/Hash/Walk`](Vrf/Hash/Walk/THEOREMS.md) | The secret walk (Theorem 6 of d-hash) | 9 | 1 |
| [`Vrf/Lattice`](Vrf/Lattice/THEOREMS.md) | The lattice VRF | 85 | 3 |
| [`Vrf/Math`](Vrf/Math/THEOREMS.md) | Theorems of the single files | 7 | 1 |
| [`Vrf/Math/Ahead`](Vrf/Math/Ahead/THEOREMS.md) | Oracle points drawn before the run | 2 | 1 |
| [`Vrf/Math/Ascon`](Vrf/Math/Ascon/THEOREMS.md) | Ascon's rounds as polynomials | 17 | 1 |
| [`Vrf/Math/Chains`](Vrf/Math/Chains/THEOREMS.md) | Chains that cover an order | 10 | 1 |
| [`Vrf/Math/Cosets`](Vrf/Math/Cosets/THEOREMS.md) | Uniform rows modulo a power of two | 25 | 1 |
| [`Vrf/Math/Cut`](Vrf/Math/Cut/THEOREMS.md) | Cuts in a graph of inputs | 14 | 1 |
| [`Vrf/Math/Database`](Vrf/Math/Database/THEOREMS.md) | The database lemma | 7 | 1 |
| [`Vrf/Math/Edges`](Vrf/Math/Edges/THEOREMS.md) | Edges of a line, and the walk | 21 | 1 |
| [`Vrf/Math/Ideal`](Vrf/Math/Ideal/THEOREMS.md) | Ideal permutations and ciphers, and the H-coefficient method | 9 | 1 |
| [`Vrf/Math/Info`](Vrf/Math/Info/THEOREMS.md) | Entropy and concentration on finite spaces | 11 | 1 |
| [`Vrf/Math/Keccak`](Vrf/Math/Keccak/THEOREMS.md) | Keccak's rounds as polynomials | 2 | 1 |
| [`Vrf/Math/Late`](Vrf/Math/Late/THEOREMS.md) | Cells that are opened late | 28 | 1 |
| [`Vrf/Math/Leftover`](Vrf/Math/Leftover/THEOREMS.md) | Leftover hashing and a change of modulus | 20 | 1 |
| [`Vrf/Math/Named`](Vrf/Math/Named/THEOREMS.md) | LWE with many named secrets | 2 | 1 |
| [`Vrf/Math/Negacyclic`](Vrf/Math/Negacyclic/THEOREMS.md) | Coefficients of a uniform matrix times a fixed vector | 24 | 1 |
| [`Vrf/Math/Numeric`](Vrf/Math/Numeric/THEOREMS.md) | Real inequalities by evaluation in the kernel | 6 | 1 |
| [`Vrf/Math/Query`](Vrf/Math/Query/THEOREMS.md) | Query trees: posteriors, redrawing and the learner of likely points | 18 | 1 |
| [`Vrf/Math/Rounds`](Vrf/Math/Rounds/THEOREMS.md) | Lucky answers of random oracles | 8 | 1 |
| [`Vrf/Math/Streams`](Vrf/Math/Streams/THEOREMS.md) | Values written into a uniform string | 10 | 1 |
| [`Vrf/Math/Sumcheck`](Vrf/Math/Sumcheck/THEOREMS.md) | Multilinear extensions and sumcheck rounds | 5 | 1 |
| [`Vrf/Math/TableGauss`](Vrf/Math/TableGauss/THEOREMS.md) | The table sampler for discrete Gaussians | 25 | 1 |
| [`Vrf/Math/Torus`](Vrf/Math/Torus/THEOREMS.md) | A uniform row against a fixed short vector | 13 | 1 |
| [`Vrf/Nizk`](Vrf/Nizk/THEOREMS.md) | Games of zero-knowledge proof systems | 24 | 1 |
| [`Vrf/Qrom`](Vrf/Qrom/THEOREMS.md) | Quantum queries to the hash | 88 | 1 |
| [`Vrf/Ring`](Vrf/Ring/THEOREMS.md) | Ascon ring VRF | 347 | 3 |
| [`Vrf/Select`](Vrf/Select/THEOREMS.md) | Selection, chains and grinding on random oracles | 27 | 1 |
| [`Vrf/Symmetric/AesMode`](Vrf/Symmetric/AesMode/THEOREMS.md) | The VRF from AES with a hashed key | 6 | 1 |
| [`Vrf/Symmetric/AesSum`](Vrf/Symmetric/AesSum/THEOREMS.md) | The VRF from a sum of two AES calls | 15 | 1 |
| [`Vrf/Symmetric/AnyKey`](Vrf/Symmetric/AnyKey/THEOREMS.md) | The Ascon VRF under any key, and on bytes | 29 | 1 |
| [`Vrf/Symmetric/Ascon`](Vrf/Symmetric/Ascon/THEOREMS.md) | The constraints of the Ascon VRF | 17 | 1 |
| [`Vrf/Symmetric/Crate`](Vrf/Symmetric/Crate/THEOREMS.md) | The VRF of the crate against quantum queries | 22 | 1 |
| [`Vrf/Symmetric/Ideal`](Vrf/Symmetric/Ideal/THEOREMS.md) | The Ascon mode on an ideal permutation | 20 | 1 |
| [`Vrf/Symmetric/Keys`](Vrf/Symmetric/Keys/THEOREMS.md) | Binding public keys for symmetric VRFs | 25 | 1 |
| [`Vrf/Symmetric/Many`](Vrf/Symmetric/Many/THEOREMS.md) | Pseudorandomness for many users | 29 | 1 |
| [`Vrf/Symmetric/ManyCrate`](Vrf/Symmetric/ManyCrate/THEOREMS.md) | The VRF of the crate against quantum queries, for many owners | 18 | 1 |
| [`Vrf/Symmetric/ManyIdeal`](Vrf/Symmetric/ManyIdeal/THEOREMS.md) | Many owners on an ideal permutation | 17 | 1 |
| [`Vrf/Symmetric/ManyPredict`](Vrf/Symmetric/ManyPredict/THEOREMS.md) | Prediction with tests and checks, for many owners | 5 | 1 |
| [`Vrf/Symmetric/ManyQuantum`](Vrf/Symmetric/ManyQuantum/THEOREMS.md) | Secrecy against quantum queries, for many owners | 40 | 1 |
| [`Vrf/Symmetric/Pins`](Vrf/Symmetric/Pins/THEOREMS.md) | Pins on the frame, its games and its budgets | 15 | 1 |
| [`Vrf/Symmetric/Predict`](Vrf/Symmetric/Predict/THEOREMS.md) | Prediction with tests and checks on an ideal permutation | 9 | 1 |
| [`Vrf/Symmetric/Quantum`](Vrf/Symmetric/Quantum/THEOREMS.md) | Secrecy of a frame against quantum queries | 39 | 1 |
| [`Vrf/Symmetric/Rows`](Vrf/Symmetric/Rows/THEOREMS.md) | The other symmetric VRFs | 94 | 1 |
| [`Vrf/Symmetric/Ruled`](Vrf/Symmetric/Ruled/THEOREMS.md) | The Ascon VRF under the rules for quantum secrecy is unique and correct | 11 | 1 |
| [`Vrf/Symmetric/Secret`](Vrf/Symmetric/Secret/THEOREMS.md) | Pseudorandomness from the listing game | 44 | 1 |
| [`Vrf/Symmetric/Sets`](Vrf/Symmetric/Sets/THEOREMS.md) | Several parameter sets in one game | 14 | 1 |
| [`Vrf/Symmetric/Sharp`](Vrf/Symmetric/Sharp/THEOREMS.md) | Keyed permutations against classical queries | 15 | 1 |
| [`Vrf/Symmetric/Written`](Vrf/Symmetric/Written/THEOREMS.md) | Simulators, quantum counts and the ideal permutation, on strings | 18 | 1 |
| [`Vrf/Transparency`](Vrf/Transparency/THEOREMS.md) | Key transparency with private labels and key rotation | 625 | 3 |
| [`Vrf/Vole/Aes`](Vrf/Vole/Aes/THEOREMS.md) | The AES trees are sound for an ideal cipher | 24 | 1 |
| [`Vrf/Vole/AesHide`](Vrf/Vole/AesHide/THEOREMS.md) | The AES trees hide for an ideal cipher | 58 | 1 |
| [`Vrf/Vole/CipherSound`](Vrf/Vole/CipherSound/THEOREMS.md) | Soundness of the proof with AES trees | 19 | 1 |
| [`Vrf/Vole/Complete`](Vrf/Vole/Complete/THEOREMS.md) | Honest proofs are accepted | 31 | 1 |
| [`Vrf/Vole/Count`](Vrf/Vole/Count/THEOREMS.md) | Counting openings of seed trees | 20 | 1 |
| [`Vrf/Vole/Endings`](Vrf/Vole/Endings/THEOREMS.md) | The endings of lean.py, lean.c and ref.py: no third hash at degree 2, and one hash with Δ = 0 accepted | 52 | 1 |
| [`Vrf/Vole/Gadget`](Vrf/Vole/Gadget/THEOREMS.md) | Residue masks by Chinese remaindering | 20 | 1 |
| [`Vrf/Vole/Hide`](Vrf/Vole/Hide/THEOREMS.md) | Zero knowledge of the proofs | 50 | 1 |
| [`Vrf/Vole/Padded`](Vrf/Vole/Padded/THEOREMS.md) | Padded messages in VOLE in the head | 7 | 1 |
| [`Vrf/Vole/Quantum`](Vrf/Vole/Quantum/THEOREMS.md) | Soundness against quantum queries | 53 | 1 |
| [`Vrf/Vole/QuantumHide`](Vrf/Vole/QuantumHide/THEOREMS.md) | Zero knowledge against quantum queries | 109 | 1 |
| [`Vrf/Vole/Rounds`](Vrf/Vole/Rounds/THEOREMS.md) | Lucky challenges in each round | 15 | 1 |
| [`Vrf/Vole/Sound`](Vrf/Vole/Sound/THEOREMS.md) | Extraction and soundness of the proofs | 52 | 1 |
| [`VrfRefine/AsconRing`](ties/VrfRefine/AsconRing/THEOREMS.md) | The crate ascon-ring-vrf | 71 | 1 |
| [`VrfRefine/AsconRingHash`](ties/VrfRefine/AsconRingHash/THEOREMS.md) | The hashes of the crate ascon-ring-vrf | 5 | 1 |
| [`VrfRefine/AsconRingRaw`](ties/VrfRefine/AsconRingRaw/THEOREMS.md) | The games of the crate ascon-ring-vrf, with one random oracle for SHAKE128 | 19 | 1 |
| [`VrfRefine/AsconVrf`](ties/VrfRefine/AsconVrf/THEOREMS.md) | The crate ascon-vrf | 28 | 1 |
| [`VrfRefine/AsconVrfHash`](ties/VrfRefine/AsconVrfHash/THEOREMS.md) | The oracles of the crate ascon-vrf: SHAKE and AES | 8 | 1 |
| [`VrfRefine/AsconVrfRaw`](ties/VrfRefine/AsconVrfRaw/THEOREMS.md) | The crate ascon-vrf with SHAKE as random oracles on strings | 23 | 1 |
| [`VrfRefine/LatticeVrf`](ties/VrfRefine/LatticeVrf/THEOREMS.md) | The crate of the lattice VRF | 46 | 1 |
| [`VrfRefine/Primitives`](ties/VrfRefine/Primitives/THEOREMS.md) | The shared primitives: SHAKE, AES, binary fields and Ascon | 14 | 1 |
| [`VrfRefine/Raw`](ties/VrfRefine/Raw/THEOREMS.md) | One hash on strings in place of typed tables | 13 | 1 |
| [`VrfRefine/Rotatable`](ties/VrfRefine/Rotatable/THEOREMS.md) | The crate rotatable-vrf: keys, labels, direct proofs and rotations | 84 | 1 |
| [`VrfRefine/RotatableHash`](ties/VrfRefine/RotatableHash/THEOREMS.md) | SHAKE in the crate for rotation | 4 | 1 |
| [`VrfRefine/RotatableRaw`](ties/VrfRefine/RotatableRaw/THEOREMS.md) | The crate rotatable-vrf with oracles on strings | 16 | 1 |
| [`VrfRefine/TableVrf`](ties/VrfRefine/TableVrf/THEOREMS.md) | The crate table-vrf and its chain tree | 35 | 1 |
| [`VrfRefine/TableVrfHash`](ties/VrfRefine/TableVrfHash/THEOREMS.md) | SHA-256 in the crate table-vrf | 10 | 1 |
| [`VrfRefine/Walk`](ties/VrfRefine/Walk/THEOREMS.md) | The secret walk on SHA-256 | 1 | 1 |
