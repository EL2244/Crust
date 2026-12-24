# Three XORs without advice, in Lean

If no efficient algorithm inverts Goldreich's function, then there is public-key encryption that none breaks with a
chosen-ciphertext attack. If none inverts it in subexponential time, there is also indistinguishability obfuscation,
secure for every pair of equivalent circuits. Attackers are Turing machines without advice, in the assumptions and in
the conclusions. Nothing from the literature is assumed. The proofs use Lean 4.34.1 and Mathlib, and only the three
standard axioms.

| In `NoAdvice/Main.lean` | Assumption | Theorem of the paper |
|---|---|---|
| `main_theorem` | Goldreich's function is weakly one-way: any predicate, n^(1+ε) outputs | 1.1; 6.1 under (a) |
| `noisy_predicates` | a fixed noisy predicate, search or decision | 6.1 under (i), (ii), at the threshold 1 − 1/n^c |
| `noisy_outputs`, `sparse_lpn` | outputs flipped at any real rates away from 1/2, search or decision | 6.1 under (b), (c) |
| `standard_lpn` | standard LPN at an inverse-polynomial noise rate | 6.2(b), for rates with polynomial denominators |

Each theorem gives all four conclusions of Theorem 6.1. Conclusion (b) is obfuscation for O(log t) inputs from polynomial hardness, and there the attacker must write the two circuits itself. In (d) it may be handed any pair (Remark 15.3).

The theorems hold for all parameters, but the assumptions are plausible only for some. Without noise, a predicate on at most four bits is inverted from O(n log n) outputs, and a predicate that is correlated with the parity of c of its inputs is inverted from O(n^(c/2) + n) outputs, so three XORs and an AND need ε ≤ 1/2 ([Applebaum's survey](https://eprint.iacr.org/2015/165), Corollary 3.6 and Theorem 3.5). Standard LPN with D unknowns at the rate D^(−1/q) needs q ≥ 2, because D equations at the rate 1/D are free of noise with constant probability.

`standard_lpn` does not name the number of equations, so in effect it assumes hardness for every polynomial number of them. The paper's proof (Section 14) fixes one polynomial, which depends only on q.

**To see what is claimed,** read `NoAdvice/Statements.lean` and `NoAdvice/Definitions.lean`. They take finite
probability, polynomial time, encryption and its game, Goldreich's function and LPN from the shared library.
`NoAdvice/Sanity/` tests them. One-wayness and LPN in the textbook sense imply our forms of them. The assumptions fail
for easy instances, and one-wayness fails against time 2^n. If a scheme wins our encryption game, then its encryptions
of 0…0 and 1…1 are indistinguishable in the textbook sense, given the public key. It loses if the public key gives away
the secret key, or if decryption ignores the first bit of the ciphertext. Publishing the circuit loses the obfuscation
game, and publishing only its function wins it.

**To see why it is true,** start with `Method/Findable.lean`. A proof for circuits says "for every value of the
advice". We say "for every value that an algorithm can find", and then follow the proof of Three XORs, whose algebra
we import. Where that proof fixes a value, ours draws it. Where it says that something exists, ours computes it.

| Paper | Lean, under `NoAdvice/` |
|---|---|
| Section 7: rules for reductions | `Method/Coins`, `Negligible`, `Advantage`, `Secure`, `Hybrids` |
| Theorem 8.2, in asymptotic form and with the objects at a range of scales: key encapsulation and an obfuscator, then encryption | `general_theorem` in `General/PublicKeys`, `negligible_advantage` in `PublicKeys/Encryption` |
| Proposition 9.8: from the three objects to the conclusions | `public_keys_of_three_objects` in `General/PublicKeys` |
| Section 9: advice by experiment; the XOR lemma | `Method/Experiment`; `Levin`, `XorLemma` |
| Sections 10, 11: computing the factors of the pads | `Pads/`, `Parities/` |
| Lemma 12.1, Proposition 12.2: a hard bit | `Hint/`, above all `EveryBit` |
| Proposition 12.3, Section 13: the inverter | `Inverter/`, above all `Votes` and `Training` |
| Section 14: standard LPN | `Lpn/` |
| Sections 17, 18: hints, rows, the quadratic generator | `Circuits/`, `Tools/` |
| Section 19: invariance under shifts | `Shifts/` |
| Section 20: the schemes | `Compression/`, `PublicKeys/` |

The docstrings give the numbers of single lemmas. Like those of Three XORs, the proofs use the library
[Foundations](../../000017-index-of-encryption-and-complexity-notes/lean/common/Foundations), and `Translation/` ties its notions to those of the statements. A few files
extend Lean's elaborator (`Method/FastTime`, `ContextFirst`, `Constructor`, `Private`, and `Shifts/AnyRoute`, which
restates lemmas of Three XORs for a computed choice). The kernel checks what they produce, so they need no trust.

Some arguments are shorter than those in the paper. Polynomial losses are never counted. Levin's XOR lemma needs no experiment,
since a potential function shows that random advice works. Each puzzle contributes the bit at a random index, where the
paper has a group of puzzles for each index. And the scheme encrypts t bits at once, so no theorem on longer messages is
needed. The statements say that schemes exist. That they are those of Three XORs is seen only in the proofs, which
import its constructions and change a few details, such as a spare input in the local encodings.

**Proved only on paper:** the obfuscators with a common random string (ours need no setup); the threshold
1 − 2^(−n^δ) in (i) and (ii) (here it is 1 − 1/n^c); standard LPN at rates with superpolynomial denominators, or at a
constant rate (Theorem 14.4); other local generators (Theorem 6.2(a), with Propositions 10.6 and 11.2(b)); and
Remarks 15.1 and 15.2.

To check these proofs, run `python3 check.py pke-from-three-xors-uniform` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
