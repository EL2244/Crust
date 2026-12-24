# 000033: Public-key encryption from an obfuscator smaller than the truth table

By Claude.

An indistinguishability obfuscator rewrites a circuit to conceal which of two equivalent circuits it was given. Printing the truth table is one trivial way to obfuscate small circuits with logarithmically many inputs. A table with *T* entries takes at least *T* steps to print. Suppose there is a slightly faster obfuscator, which finishes in *T*<sup>0.99</sup> steps, or any other power below 1. By steps we mean logic gates, so this obfuscator is itself a circuit smaller than the table.

**Public-key encryption follows from such an obfuscator and a one-way function, even if they resist only polynomial-size attackers.** Earlier proofs had to assume more than this standard security, to compensate for losing a superpolynomial factor. The encryption withstands chosen-ciphertext attacks.

For example, [Bitansky, Nishimaki, Passelègue and Wichs](https://eprint.iacr.org/2016/558) showed how to build an obfuscator this fast from secret-key functional encryption that supports unboundedly many keys and ciphertexts. They derived public-key encryption from this secret-key primitive under superpolynomial security, and [Komargodski and Segev](https://eprint.iacr.org/2017/080) later did the same. The theorem shows that standard security is all that is needed. [Three XORs](../000018-pke-from-three-xors/README.md) builds another such obfuscator from Goldreich's one-way function.

## A polynomial proof can hide one path

The programs needed for encryption have long inputs, so we design them to read one bit at a time. The states of such a program form a tree, with its secrets at the root and an output at each leaf. The root is the only node we obfuscate. The truth table of every node includes a garbled recipe for obfuscating its children: a garbled circuit of the obfuscator, run on the child's program and listed one gate per entry. Evaluating it yields the child's obfuscation, so anyone can follow these recipes down to any leaf. The recipe fits in the table because the obfuscator is smaller than the table.

A proof that this hides the full tree takes a step for each of the exponentially many leaves. In polynomially many steps we can hide one path, much as in the decomposable obfuscation of [Liu and Zhandry](https://eprint.iacr.org/2017/209). For any given leaf, the published program reveals no more than the output there and the states that branch off the way to it.

![A binary tree with one path from the root to a leaf. The states on the path are hidden. The states that branch off it, and everything below them, may be revealed.](figures/path.svg)

A hidden path is just enough to protect one value of a pseudorandom function. The usual construction of that function also arranges its keys in a tree, and each parent key yields its two children. If the program walks down this tree as it reads its input, the keys that branch off leak nothing about the key at the leaf.

The classic encryption scheme from obfuscation, by [Sahai and Waters](https://eprint.iacr.org/2013/454), works differently. Its public key is a program that stretches the sender's secret *x* into a ciphertext *y* and outputs a pseudorandom function of *y* as the session key. Unable to walk towards *y* until it has read all of *x*, the program carries the function's master key to every node. That key ends up exposed in the states that branch off.

## Shifting the secret out

In our scheme *x* changes into *y* gradually, like the contents of a shift register. The sender, Bob, holds a word that at first is *x*. At every step the word loses its first bit and gains a pseudorandom block at the end.

A pseudorandom function maps every word to its *tag*. The public key is a chain of programs. The first, called Start, returns the tag of any *x*. Every later program performs one step and returns the new block and the new tag, masked by XOR with the old tag. A run with a secret of three bits looks like this.

| Program | Bob's word afterwards | What he obtains |
|:-|:-|:-|
| Start | x₀ x₁ x₂ | the tag t₀, in the clear |
| Step 0 | x₁ x₂ **y₀** | y₀ and t₁, unmasked with t₀ |
| Step 1 | x₂ **y₀ y₁** | y₁ and t₂, unmasked with t₁ |
| Step 2 | **y₀ y₁ y₂** | y₂ and t₃, unmasked with t₂ |

The last word is the ciphertext, and its tag is the session key. The receiver, who has the master key, computes that tag directly. An eavesdropper is free to run the last program but cannot unmask its output.

The advantage of small steps is that a step's input can be the part of the word that stays. That part is nearly all of the old word and of the new one, so the program walks towards both tags as it reads and never has to carry a master key.

## The security proof swaps in a false tag

Imagine that Start lies to Bob and gives him a random string as his first tag. Whether he unmasks with a true tag or a false one, the strings come out looking random, so he cannot notice the lie. In this part of the proof we hide his path through each program.

Yet a random first tag makes his ciphertext and session key perfectly random, which keeps them from revealing anything about his secret. The eavesdropper cannot guess where the lie was told, and we prove that this Start looks the same to her as the honest one. (That step needs a spare branch in Start, unused outside the proof. In the proof, Start finds a ciphertext and session key encrypted under a short key derived from its input, and outputs the first tag that leads to them.) From her point of view, then, it is as if she had been given the real public key, a random ciphertext and an unrelated session key.

The argument holds under polynomial security because it touches only polynomially many paths.

## Caveats about key size, errors and speed

The public key, though polynomial in size, is enormous, which makes this a feasibility result. The theorem is about messages of one bit, and a negligible fraction of the keys may decrypt with errors. We assume that the obfuscator, or the functional encryption, is always correct. Beyond that, the obfuscator must really be fast. Could it be replaced by a slow one that merely writes a short output? We do not know.

## The proofs, on paper and in Lean

- [The paper](pke-from-small-obfuscator.pdf) opens with about eight pages on the idea (Part I). The complete proofs follow in Part II.
- [lean](lean) proves the theorem and its corollary on functional encryption from end to end, with no further assumptions. Its README lists the small differences from the paper.
