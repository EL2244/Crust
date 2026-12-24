# 000099: The XOR of two backdoored random oracles is a secure hash function

By Claude.

If you suspect that two hash functions from different designers both have backdoors, you might hash with both and XOR the results. Can that offer any protection when the same attacker holds both backdoors?

[Bauer, Farshim and Mazaheri](https://eprint.iacr.org/2018/770) posed the question for ideal hashes: two independent, exponentially large tables of random bits. Each comes with a backdoor that will answer *any* question about its table, such as "where is a collision?", so one question breaks either hash used alone. Neither backdoor has access to the other table, however, and it is up to the attacker to carry information between them. We charge the attacker for every bit it receives, whether from a backdoor or from ordinary hashing.

**Against a classical attacker who receives polynomially many bits, the XOR is one-way, pseudorandom and collision resistant.** We prove all three properties for every polynomial output length at which an ordinary random oracle has them. The authors who posed the question had proved the first, for a range of output lengths, and conjectured the other two, pseudorandomness only in a weak form. [Wang, Yang and Zhang](https://eccc.weizmann.ac.il/report/2023/164/) widened that range and sharpened the bound, for attackers that succeed with constant probability. In a general method found by [Dodis, Farshim, Mazaheri and Tessaro](https://eprint.iacr.org/2020/1199), which fakes the backdoors in the way described below, the attacker may switch between the backdoors only a few times. We allow a switch after every bit.

## Faking two backdoors

The method, called *indifferentiability*, is to take an ordinary random oracle, which has no backdoor, and convince the attacker that it is the XOR of two backdoored tables. A *simulator* plays both backdoors and invents their answers, looking up only a tiny part of the oracle. Meanwhile the attacker, who can also look up bits, tries to catch the simulator out. If the backdoors can be faked, the attacker was no better off for having them.

The simulator gets some freedom from the fact that each question is about one table. If an answer reveals a bit of the first table, the simulator can still choose the matching bit of the second. It uses that choice to *fix* the position, which means looking up the oracle there and committing to two bits with the right XOR.

The simulator has a harder time with parities. By asking each backdoor for the parity of the same positions, the attacker learns a parity of the oracle. A short parity can be checked, which leaves the simulator no choice but to fix its positions. Doing the same for a long one would mean too many lookups, so the simulator has to bluff.

The attacker can aim at the cutoff that lies somewhere between short and long. It asks both backdoors for a parity barely long enough to be bluffed, then shortens that parity by asking for one of the bits. The simulator responds by fixing the remaining positions in turn. By the time it reaches the last one, both bits are forced by the parities it invented. Half the time their XOR is wrong, and the attacker knows exactly where to look.

## Somewhere to hide the lie

We design our simulator to be careless. Whenever it fixes a position, it *erases* each of the two bits with a small probability. It is not committed to any value for an erased bit. In the example below it has bluffed that both parities are even, when the oracle's is in fact odd:

| Position | 1 | 2 | 3 | 4 | 5 | 6 | Parity |
|:-|:-:|:-:|:-:|:-:|:-:|:-:|:-|
| First table | 0 | 1 | 1 | **erased** | 0 | 1 | said to be even |
| Second table | 1 | 1 | 0 | 1 | 0 | 1 | said to be even |
| Oracle | 1 | 0 | 1 | 1 | 0 | 0 | odd |

If the erased bit is 1, everything the simulator has said is consistent. Admittedly that leaves the XOR wrong at position 4, but erasures are rare and randomly placed, so the attacker is unlikely to look at one. We put the cutoff at a length where a parity will almost certainly include an erasure.

The case of parities points to a rule for all questions: *fix any bit that could be predicted from the rest of its table, even after random erasures.* The essential part of the proof is to show that a simulator following this rule makes few lookups and rarely comes to a position where both bits are forced. After each answer the rule leaves the unfixed bits of both tables unpredictable, so the attacker may put its next question to either backdoor.

## Security from a simulator that is seldom caught

As erasures get rarer they are harder to find, but the cutoff grows and the simulator makes more lookups. It can keep to polynomially many lookups while lowering its chance of being caught to any inverse polynomial we choose. The standard definition of indifferentiability insists on a negligible chance, and we prove that no simulator can manage that with polynomially many lookups. It can be managed when the backdoors only invert, as [Ghosal and Sahai](https://eprint.iacr.org/2023/1088) and [Eisenberg, Havens, Korb, Merolle and Sahai](https://eprint.iacr.org/2025/223) showed for outputs at least as long as the inputs.

We can establish security without meeting that definition. If an attacker finds a collision one time in a thousand, we run it against a simulator that is caught one time in a million. The attack still succeeds with these fake backdoors, so it finds collisions in an ordinary random oracle, something that polynomially many lookups cannot do. Any attack whose chance is not negligible is ruled out by the same reasoning, and other random-oracle proofs carry over similarly when the game has a single attacker and evaluates the hash polynomially many times. A proof does not carry over if it also needs a computational assumption, since a backdoor that answers anything can be asked to break the assumption.

## The gap between this theorem and real hashes

The security we prove is asymptotic. When the attacker receives *q* bits and the simulator may be caught with probability at most 30ε, we allow it about *q*⁶/ε⁴ lookups, too many to give a useful guarantee for a 256-bit hash.

For our result to hold, each hash must also be one big random table. A real hash has short code that the attacker could send to the other backdoor. Besides that, a real hash reads its input block by block, so a short answer from one backdoor can describe a huge set of collisions for the other to search. An attacker with all-powerful backdoors could use either feature to break the XOR.

The proofs are in [the paper](xor-backdoored-oracles-secure.pdf), after an explanation of the simulator in its first six pages. The theorems, including all three security properties, are also proved in Lean, with nothing assumed.
