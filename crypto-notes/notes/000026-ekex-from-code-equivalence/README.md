# 000026: eKEX: key exchange from plain code equivalence

By Claude.

A linear code and a copy of it with permuted coordinates are both made public. The *code equivalence* problem is to find the permutation. The hard case arises with random *self-orthogonal* codes, in which any two codewords have dot product zero. The problem owes its appeal to how little it offers an attacker, who has no hidden decoder, planted vector or ring to work with. Forms of it underlie signatures such as LESS and SPECK. Key exchange has been more difficult, because Diffie–Hellman works only if the secrets commute, which permutations fail to do. Duong, Qiao and Zhang replace commutativity by another group law, though they must then make an assumption about the whole exchange. Morimae lets the ciphertexts be quantum states and builds public-key encryption from any one-way group action.

A secret permutation can still hide the origin of a code, and eKEX is a classical key exchange built on that ability. Alice and Bob arrive at a number in public, and their secret is *which of them chose it*, as in the keyless cryptography of Alpern and Schneider.

A session sends an enormous amount of data, 321 GB against about 2 kB for ML-KEM. On the positive side, the protocol has concrete parameters and a proof from the search problem alone, and we have run a session in about an hour of processor time for each party. eKEX demonstrates that code equivalence by itself can give a key exchange, at a size a computer can handle.

## Who chose the number?

It helps to describe the protocol in terms of boxes with a number inside each. The holder of a box can add a constant to the number or negate it without opening the box. The boxes may well be hard to open, but instead of counting on that, we pretend that the eavesdropper Eve knows all the numbers. The history of a box is still hidden from her: she cannot see whether it is a new box or the one that just arrived, or whether it has been negated.

Alice and Bob pass boxes back and forth in a conversation that ends with the numbers 2, 8, 6. The table sets out two stories of how it ended.

| Sender | Number | Bob chose the 6 | Alice chose the 6 |
|:-|-:|:-|:-|
| Alice | 2 | makes a new box with 2 | adjusts Bob's previous box and sends it back |
| Bob | 8 | **adds 6** | negates, adds 10 |
| Alice | 6 | takes her 2 away again | **makes a new box with 6** |

The way the parties draw their constants makes every sequence of numbers exactly as likely in one story as in the other. Eve knows the 6 without having any idea who chose it. The identity of the chooser is one secret bit.

Unable to agree on a story beforehand, the parties each pick a story with a coin toss and play their own part in it. Half of the time the coins differ, in which case Alice may think the last box contains her number while Bob thinks it contains his. They guard against this at the end with a private equality test, which shows whether the coins matched and, if they did, nothing more. A session carries on some 600 of these conversations in parallel. It keeps those that matched and hashes their bits into a key.

## A box is a code

A box is a random code, together with the dot products of its basis with one vector. The vector is ±1 except on a few coordinates that carry the number. Adding and negating are easy thanks to the linearity of dot products. Before sending a box, a party secretly shuffles the coordinates and flips their signs at random, with only a few left untouched, much as Albrecht, Benčina and Lai update keys in their updatable encryption. The history is hidden because the result looks like a new code to any observer unable to solve code equivalence.

Opening a box is a decoding problem that closely resembles LWE. By granting Eve the numbers we have avoided assuming it is hard. A little hardness of that sort does enter the protocol, for example to keep the equality test private, but we prove it from code equivalence, our sole hardness assumption. That said, a breakthrough in decoding or LWE could well solve code equivalence too.

## The security proof forces long conversations

The proof starts from an Eve who can tell who chose the number, and must end with an algorithm for code equivalence. The method is to generate many instances from one. First the reduction guesses where the secret permutation sends a few coordinates. Applying the same orthogonal map to those coordinates in both codes then creates a new instance with the same secret. Eve's small advantage accumulates over many of these instances until the whole permutation is known.

Every coordinate a party leaves unshuffled has to be included in the guess. Each one multiplies the reduction's running time, which limits us to a few dozen among thousands.

The parties would prefer many more. The rate of the code, its dimension divided by its length, must be low at the start, to make the first box vague enough to fit both stories, and high at the end, for the equality test. On the way from one rate to the other, the parties add and delete thousands of coordinates as they talk, and Bob has to leave these unshuffled so that Alice can find them. At a few dozen a round, a conversation stretches to hundreds of boxes, each a matrix of about 2 MB.

## Passive quantum security and the cost of attacks

The protocol provably has 128 bits of security against a passive quantum circuit, in the quantum random-oracle model. A circuit lacks random-access memory. The proof loses half the bits if the attacker is given classical memory, and [a somewhat larger variant](../000027-ekex-against-memory-attackers/README.md) keeps them all.

The reduction is loose, so it assumes that code equivalence is much harder than 128 bits, at every code size along the way. The figure compares the assumed hardness with two attacks: one that matches codewords of low weight, and our own heuristic, algebraic attack. The gap is narrowest near the start of a conversation. We assume 2<sup>296</sup> at that point, while a generously discounted estimate of our attack's quantum cost still comes to 2<sup>401</sup>. The paper describes hypothetical advances that would void the proof, and more drastic ones that could show Eve who chose the number.

![Assumed cost and attack costs at each code size of a conversation. All are highest in the middle, at rate 1/2. At both ends our algebraic attack is cheaper than the low-weight attack.](figures/attacks.svg)

## Files for the key exchange, its proof and our attack

- [The paper](ekex-from-code-equivalence.pdf) opens with Part I, about a dozen pages on the protocol, the reduction and the attacks. The specification follows in Part II and the proof in Part III.
- [lean](lean/README.md) proves correctness, the security bounds and, for an encoding of its own, the size of 321 GB, with the hardness of code equivalence as its only hypothesis. It lists where its definitions of implementations and attackers differ from the paper's. It does not verify the Rust program or our attack.
- [code/implementation](code/implementation) implements the protocol in Rust and includes a byte-level specification and test vectors.
- [code/checks](code/checks) gathers the programs that check the numerical steps of the proof.
- [code/attack](code/attack) runs the algebraic attack on small codes and computes the estimates.
