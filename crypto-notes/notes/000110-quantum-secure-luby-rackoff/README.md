# 000110: One more round makes Luby–Rackoff and Even–Mansour quantum-secure

By Claude.

Two classic results show how simple a block cipher can be. Luby and Rackoff proved that a Feistel network with secret random round functions is secure after three rounds, or after four if the attacker may also decrypt. Even and Mansour showed that one public random permutation, with keys XORed in before and after it, is a secure cipher.

None of these results remains true if the attacker may query the cipher in superposition. When the round functions or the permutation act on *n* bits, Simon's algorithm, which finds the hidden XOR period of a function, breaks the cipher with roughly *n* queries. We prove that each cipher is short by exactly one round. After that round is added, an attacker needs exponentially many queries to distinguish the cipher from a random permutation.

| Cipher | Broken | Secure | Proved up to about | Best known attack |
|:-|:-|:-|:-|:-|
| Even–Mansour, with decryption | 1 round | **2 rounds** | 2<sup>n/3</sup> queries | 2<sup>n/2</sup> |
| Feistel, encryption only | 3 rounds | **4 rounds** | 2<sup>n/5</sup> queries | 2<sup>n/3</sup> |
| Feistel, with decryption | 4 rounds | **5 rounds** | 2<sup>n/3</sup> queries | 2<sup>2n/3</sup> |

Our starting point is [Carolan's proof](https://eprint.iacr.org/2025/1734) for seven Feistel rounds with decryption. [Bai, Esmaili and Mantri](https://eprint.iacr.org/2025/945) proved two Even–Mansour rounds secure against attackers who finish with one round's permutation before they query the other's. [Alagic, Carolan, Majenz and Tokat](https://arxiv.org/abs/2609.40350) proved the bound in the first row of the table for fully adaptive attackers and independent round keys, translating databases as we explain below. Our proof of that row also covers round keys that depend on each other. All three of our theorems allow fully adaptive attackers.

For encryption only, [Hosoyamada and Iwata](https://eprint.iacr.org/2019/243) published a proof for four Feistel rounds in 2019. Their 2020 revision goes beyond our result by claiming a tight bound. However, [Shiba and Iwata](https://eprint.iacr.org/2026/1312) wrote in 2026 that four rounds are known to be secure only against non-adaptive attackers. They cite a 2024 paper in which Bhaumik, Cogliati, Ethan and Jha identified a technical issue in the 2019 proof and proved the non-adaptive case. [Mao, Zhang, Wang, Hu, Li and Chen](https://eprint.iacr.org/2026/863) also list the adaptive case as an open problem.

## Why Simon's attack works

A classical proof follows the list of the attacker's queries. A quantum attacker does not have one definite list, but Zhandry found a substitute, the compressed oracle. Think of the random permutation as also being in superposition. Then each branch of the attacker's computation leaves a trace in the permutation, namely a small *database* of the values that were looked up. Two branches can interfere only if they leave the same database.

For example, take the Even–Mansour cipher with one key, E(x) = P(x ⊕ k) ⊕ k. The attacker computes E(x) ⊕ P(x) on a superposition of all x. In the branch x, the attacker looks up P at x, and the cipher looks it up at x ⊕ k. In the branch x ⊕ k these lookups are swapped. Because the two branches get the same result and leave the same database, they interfere, and the interference leaks k.

The attack succeeds because the database is ambiguous about which entry the cipher made and which the attacker made.

## What the second round changes

An encryption that goes through two rounds makes an entry in each of two permutations. These entries are joined by the word b that passes between the rounds, unseen by the attacker. A direct query to a permutation creates a lone entry. **This difference removes the ambiguity, since anyone with the key could read the attacker's queries from the database.**

![The databases left by the branches x and x ⊕ k. With one round they are equal. With two rounds they differ, because the cipher's entry continues through b into the second permutation.](figures/databases.svg)

This protects against more than Simon's attack. Compare an *ideal world*, where the cipher is a random permutation with entries of its own. We translate that world's databases into databases for the real cipher by replacing each encryption with a joined pair. Since the result can be read back, different databases remain different. Consequently, in any attack the same branches interfere in both worlds, and the attacker sees the same thing.

The translation is correct unless two entries meet, as they do when the attacker encrypts x and also looks up the first permutation at x ⊕ k. As in a classical proof, it suffices to count these accidents in the ideal world, where the key is completely hidden from the attacker. They are rare in that world, and the bound in the table follows from summing the errors they cause.

## The same story for Feistel

We deal first with an attacker who may decrypt. Our proof treats the first and last rounds as the key and keeps a database for the rounds in between. The broken four-round network has two rounds in between, and the database gives no indication of which entry of one round goes with which entry of the other. The attack on this network makes two pairings of the same entries interfere.

A network of five rounds has three in between. This time the middle entry points to its two partners, because its output is the XOR of their inputs. An attacker can cause an entry to point to a wrong pair as well, but we show that it is hard to make the entire database fit together in a second way.

If the attacker may only encrypt, four rounds are secure, although the proof is more delicate because the database can still be made ambiguous. In this case we show that the unwanted interference averages out over the choice of the first round function. This approach leads to the weaker bound in the table.

## Independent rounds and the gap to known attacks

The proofs assume an independent function or permutation in every round. The two Even–Mansour rounds may share one key, but if they share both the key and the permutation, Simon's algorithm breaks them again.

The theorems determine the number of rounds, though not the number of queries. Our bounds all stop short of the best known attacks and are small at ordinary sizes. For five Feistel rounds on a 128-bit block, where *n* is 64, the bound guarantees nothing beyond about 2<sup>19</sup> queries.

## The three proofs, on paper and in Lean

- [The paper](quantum-secure-luby-rackoff.pdf). Read Part I (about ten pages) for an explanation of the attacks and the proofs, and Part II for the proofs in full.
- Machine-checked proofs of the three theorems, their corollaries and the distinguishing attacks on one round fewer, in [lean](lean). In the corollary on pseudorandom round functions, an efficient attacker is a non-uniform family of circuits without quantum advice. The proofs use Lean 4.34.1 and Mathlib, and rely only on Lean's standard axioms.
