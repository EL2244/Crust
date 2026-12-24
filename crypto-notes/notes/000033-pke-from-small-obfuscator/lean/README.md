# Public-key encryption from an obfuscator smaller than the truth table, in Lean

Lean proves Theorem 1.1 and Corollary 1.2 from end to end:

    OneWayFunctionExists Polynomially → CompressingObfuscatorExists Polynomially → CCAEncryptionExists Polynomially
    FunctionalEncryptionExists Polynomially → CCAEncryptionExists Polynomially

Nothing else is assumed. Garbled circuits and tree pseudorandom functions are proved here, and the step from a one-way function to a generator is proved in the shared library. Algorithms are Turing machines, attackers are circuits, and messages have one bit. The scheme is the paper's shift register. The project uses Lean 4.34.1 and Mathlib.

## What to read

Before trusting these two results, read [Statements](PathHiding/Statements.lean) and the definitions of [obfuscators](PathHiding/Definitions/Obfuscators.lean) and [functional encryption](PathHiding/Definitions/FunctionalEncryption.lean), 200 lines or so. The shared library defines one-way functions, encryption and polynomial time.

[Statements/Steps](PathHiding/Statements/Steps.lean) has the theorems of Part II with their polynomial losses. It rests on the definitions of [path hiding](PathHiding/Definitions/Trees.lean) and of [the scheme](PathHiding/Definitions/Scheme.lean).

| Paper | Statement | Proof |
|:-|:-|:-|
| Theorem 1.1 | `MainTheorem` | `Main`, `Assembly` |
| The same for subexponential security | `SubexponentialForm` | `Main` |
| Work *T*<sup>0.99</sup> is enough | `AnyPowerBelowOne` | `Obfuscators/Powers` |
| Corollary 1.2 | `FromFunctionalEncryption`, `FunctionalEncryptionGivesBoth` | `FunctionalEncryption/` |
| SXiO is a special case | `SXiOIsCompressing`, `MachineSXiOIsCompressing` | `Obfuscators/Exponent`, `Machines` |
| The question of Liu and Zhandry | `CheckableEquivalencesSuffice` | `Obfuscators/LogInputs` |
| Lemma 7.4 | `DescriptionsAreCircuits` | `Obfuscators/Universal`, `Encoding/Obfuscation` |
| Lemma 8.4(a) | | `Trees/Basic` |
| Lemma 8.4(b) | `SimulationFromSiblings` | `Main` |
| Lemmas 7.9, 7.10 and 8.5 | | `Trees/Keys`, `Trees/Pseudorandom` |
| Proposition 8.6 | `ObfuscationFromPathHiding` | `Trees/Threshold` |
| Theorem 9.3 | `EncapsulationIsCorrect`, `EncapsulationIsSecure` | `Encryption/Correctness`, `Main`, `Encryption/Security` |
| Proposition 9.4 | `EncryptionIsSecure` | `Encryption/ChosenCiphertexts` |
| Lemmas 10.4 and 10.6 | | `Garbling/` |
| Theorem 11.1 | `PathHidingFromObfuscator` | `Encoding` |
| Section 12.1 | `SchemeFromObfuscator` | `Assembly/Scheme` |

The definitions are tested from both sides. An obfuscator with work *T*<sup>1.01</sup> exists unconditionally (`AnyPowerAboveOneIsFree`). Each hypothesis about obfuscators or functional encryption follows from ordinary error-free obfuscation and a one-way function (`HypothesesFollowFromObfuscation`, `SubexponentialHypothesisFollows`, `MachineSXiOFromObfuscation`), and the project of [note 000054](../../000054-nash-hardness-from-lpn/lean/README.md) derives both hypotheses of Theorem 1.1 from LPN at an inverse-polynomial noise rate. [Sanity](PathHiding/Sanity.lean) has obfuscators, a functional encryption scheme and encodings that fail the definitions. It also shows that the premises on sizes in Part II can be met, and that the conclusion gives back the one-way function.

For the idea, start with [Encryption/Security](PathHiding/Encryption/Security.lean), which tells the lie and takes it back, and with [Encoding/Descent](PathHiding/Encoding/Descent.lean), which goes down the path. Both use the notation `μ ∼[A, k] ν` of [Reductions/Alike](PathHiding/Reductions/Alike.lean), meaning indistinguishable with a loss of the *k*-th power of the size.

## Where Lean and the paper differ

- Tags are padded with zeros to a common length, and the scheme may use any three generators.
- Theorem 11.1 is proved for a variant of Construction 11.2, with lemmas to match. The node program has no room reserved for the proof. The hybrids obfuscate other programs instead. Labels encrypt the pieces of a small garbling, where in the paper they supply its pads. So garbled circuits have no public inputs, and Lemmas 10.4 and 10.6 are proved in that form.
- Explicit constants are absorbed into one unspecified exponent for each theorem.
- Theorem 11.1 is slightly stronger: the reduction adds *B* gates to the attacker, and the obfuscator need only save a factor 4(*d* + 1).
- Proposition 9.4 also bounds the size of the scheme's circuits. Lean states instead that its three algorithms run in polynomial time (`SchemeFromObfuscator`).
- `EncapsulationIsCorrect` bounds the fraction of bad keys by 2<sup>−*N*</sup>. `Scheme.truthful_encapsulate` is Theorem 9.3(a) exactly as the paper states it, for each trigger-free *v*.
- Descriptions have as many outputs as inner wires. `DescriptionsAreCircuits` has no hidden input; the projection of Lemma 7.4(b) is `exists_description`, and the universal circuit has polynomial size (`exists_universal`).
- SXiO has to be fast and correct for every number of inputs, and secure for logarithmically many.
- Decomposable obfuscation (Section 6) is not defined. Lean treats the special case through which the paper's remark goes, an obfuscator that is secure for circuits with logarithmically many inputs.

To check these proofs, run `python3 check.py pke-from-small-obfuscator` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
