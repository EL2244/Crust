# A substitution-permutation network with a security proof from LPN, in Lean

The main theorem is proved end to end: if LPN is hard at a low noise rate, then an SPN with the Toffoli S-box, an explicit bit permutation and independent round keys is a strong pseudorandom permutation. Attackers and reductions are Boolean circuits whose gates are counted, and a Turing machine prints the bit permutation in polynomial time. LPN is the only hypothesis, and Barrington's theorem is proved here. The project uses Lean 4.34.1, Mathlib and our shared library.

## What to read
To trust the result, read `SpnFromLpn/Definitions.lean` and `SpnFromLpn/Statements.lean`, about three pages. Groups, permutations, matrices and logarithms are Mathlib's. The other standard notions come from the shared library, chiefly from these files:
- `Cryptography/Definitions/`: `NoisyEquations` (LPN), `Pseudorandomness` (strong pseudorandom permutations), `Attackers` and `Levels`.
- `Complexity/Definitions/`: `Bits` (circuits) and `PolyTime`.
- `Probability/Definitions` (finite distributions) and `LinearAlgebra/Definitions/Growth` (polynomial bounds).

`Sanity.lean` tests the definitions. Three gates break the cipher if the wiring or the S-box is the identity, or if the number R of rounds has 4^R < n, and the weak PRF is broken if it makes only one cut. With unlimited time, R + 2 plaintexts break the cipher and N + 1 decks break the weak PRF, so the security is computational. The assumption is false without noise, and lies between LPN at the rate 1/√N and at a constant rate. The size in Theorem 9.19(c) is above every quasi-polynomial. `from_search_lpn` is the plainest case of the theorem, with n² rounds and search LPN at the rate 1/√N.

For the proof, start at `Main.lean` and `Cipher.lean`. `Keyed/` defines keyed circuits. Each step has a short file, and its details are in the folder of the same name.

| Paper | Lean | File |
|-|-|-|
| **Theorem 1.1** | `main` | Main |
| **Theorem 9.19** | `more_security` | Main |
| **Section 2, the deck of sixteen** | `decks_look_shuffled` | Deck |
| **Theorem 7.1** | `shuffleAndCut_isWeakPRF` | WeakPRF |
| Section 1, the place of the assumption | `assumption_between` | Sanity |
| Example 3.1 | `five_cards` | Sanity |
| Fact 6.6 for keyed gates on four wires (they generate every shuffle), Lemma 8.2 for a deck beside other wires | `shuffles_le_of_gates`, `exists_shufflesAnyhow` | Tree/Gates, Tree/AnyShuffle |
| Lemma 7.3 | `barrington` | Decoder/Programs |
| Lemma 7.4, the decoder | `noise_cancellation` | Decoder |
| Construction 8.8, Lemma 8.10 | `tree`, `tree_length` | Tree/Construction, Tree/Length |
| Lemma 8.9, one level of the tree | `node_shufflesDeck` | Tree/Level |
| Lemma 8.14(c), for one tree | `tree_shufflesDeck` | Tree |
| Lemma 8.12, Construction 8.13 | `hash_spreads`, `roundFunction` | Feistel/Hash, Feistel/RoundFunction |
| Lemmas 9.2 and 9.4 | `normal_form`, `Pipelined.run_byRound` | Belt/NormalForm, Belt/Pipeline |
| Section 9.1, the belt | `belt_runs_network` | Belt |
| Section 9.2, the Feistel network | `network_isStrong` | Feistel |
| Construction 9.13, Theorem 9.15 | `wiring`, `secure_of_lpn` | Cipher |
| Lemma 9.18 | `polynomial_scale`, `quasipolynomial_scale`, `subexponential_scale` | Scales/Choice |

## Where Lean and the paper differ
The four results in bold are stated as in the paper, with two small exceptions. Theorem 7.1 has m = t^c for t ≥ 2; it allows any encoding of Γ and a τ that is not injective, and its constants depend on these. An oracle gate returns one bit of its answer, so that a whole answer costs n gates; every level of security absorbs this factor.

The theorems say that a bit permutation exists. The one built here follows the paper's design, but is not the same bit for bit. Two numbers and two fixed circuits in it come from existence proofs, so the Turing machine is shown to exist and is not written out. For Sections 7 to 9, the other rows of the table give counterparts of the paper's lemmas, and do not check their constants. These are the main differences:
- The syndrome answers yes-or-no questions about the errors instead of carrying records.
- A tree is shown to the distinguisher as a whole table, so nothing is sampled lazily. The reduction in Theorem 9.15 therefore also loses a polynomial in the number of addresses. It is stated for n² rounds, where the paper needs only twice the square of the number of registers.
- The deck of a node is shuffled by a gadget that reads the decks of both subtrees. The LPN secret enters by negating the left stream, and a cut takes 15 parities rather than 225. This replaces Steps 4 to 6 of Lemma 8.9.
- The round function contains every tree of at most N gates. They share their address wires, and the hash acts on the whole register.
- The round function reads the same backward. The Feistel network is analyzed for fixed forward queries, and two such halves make a strong cipher.
- The belt moves eight places in a round, which leaves room for padding beside each gate. Each register scrambles its neighbor.

The numerical bounds on the constants (Remark 9.20) and the remarks of Section 5 are not formalized.

To check these proofs, run `python3 check.py spn-prp-from-lpn` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
