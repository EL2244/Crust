# The Lean proof

Lean proves that a compiler which hides its key under leakage gives public-key encryption and oblivious transfer. It also proves the paper's three answers to whether such a compiler can exist. One exists in the idealized model. One exists under LWE with a slightly superpolynomial modulus, for a contrived cipher with modular addition. And none has a fully black-box construction from obfuscation and one-way functions.

The project uses Lean 4.34.1 and Mathlib. Honest parties are polynomial-time Turing machines. One proof of the main theorem covers uniform adversaries, circuits, and uniform adversaries with oracles. The running time of every protocol and reduction is proved, and so is the XOR lemma.

## What to read

[Statements.lean](WhiteBox/Statements.lean) has the claims. For the main theorem, first read four files of [Definitions](WhiteBox/Definitions), about 400 lines in all: `Cipher`, `Settings`, `Generators` and `PublicKey`. Each later part of Statements.lean names one more. [Statements/Leakage.lean](WhiteBox/Statements/Leakage.lean) has Section 6. These files rest on Mathlib, and take some standard notions from our shared library. The chief ones are finite distributions, polynomial time, circuits, oracle algorithms, protocols, encryption and LWE. That library proves that the first two agree with Mathlib's (`Law.equivPMF`, `polyTime_iff_tm2`).

[Statements/Sanity.lean](WhiteBox/Statements/Sanity.lean) tests the definitions: for example, the hypothesis of the main theorem can be met relative to an oracle, an error-free compiler with uniform access can still be insecure, and on inputs of polynomial length machines with an empty oracle are ordinary machines. Further tests show that the other security notions can fail. They are not in the paper, and are stated beside their proofs. If the adversary's oracle simply gives the answers away, then there is no key agreement, oblivious transfer or encryption ([Sanity/Hardness.lean](WhiteBox/Sanity/Hardness.lean)), the LWE assumption is false ([Sanity/Lattice.lean](WhiteBox/Sanity/Lattice.lean)), and the one-way function and the obfuscator of Section 8 are broken ([Sanity/Obfuscation.lean](WhiteBox/Sanity/Obfuscation.lean)).

For the proofs, start with [Protocols.lean](WhiteBox/Protocols.lean). [Main.lean](WhiteBox/Main.lean) is a guide to the rest.

| Paper | Statement |
|:-|:-|
| Theorem 1.1 | `KeyHidingGivesPublicKeys` |
| Theorem 5.1, and its form with oracles (Remark 5.7) | `KeyAgreementFromGenerator`, `TransferFromGenerator`, `EncryptionFromCompiler` |
| Section 4.2, on the whitening key | `PseudorandomWhiteningSuffices` |
| Lemma 4.5 and its examples | `UniversalRoundsSpreadAddresses`, `UniversalRoundsGiveUniformAccess`, `ExamplesOfUniversalRounds` |
| Sections 3.1 and 6.1 | `FewTablesAreInsecure`, `AffineRoundsAreInsecure` |
| Proposition 6.2 | `LeakageDeterminesTheKey` |
| Theorem 6.3 | `LeakageCanBeGuessed`, `HidingAmongEquivalentKeys`, `PrecomputationFindsTheKey` |
| Theorem 7.1 and what follows it | `IdealProgramsHideTheKey`, `IdealProgramsAreSecure`, `IdealCompilersExist` |
| Corollary 8.1 | `PublicKeysWithoutKeyHiding`, `NoRelativizingConstruction` |
| Theorem 8.2 and Corollary 8.3 | `ObfuscationWithoutKeyHiding`, `NoBlackBoxConstruction` |
| Theorem 9.1 | `CompilerFromLWE`, `CompilerFromLWEWithAnyNoise` |

The other numbered lemmas are steps of these proofs, and carry their numbers in comments. The general attack of Section 6.1 is the step `not_isSecure_of_sampler`.

## What is assumed or missing

`NoRelativizingConstruction` takes as hypotheses the two published separations that the paper cites for it, `ImpagliazzoRudich` and `EncryptionWithoutTransfer`. The second is about error-free encryption and transfer, as published in a proceedings paper that outlines the proof. The step to generators with a negligible error is proved (`exists_errorFree_transfer`). The fully black-box half of Corollary 8.1 is proved without them. No other statement assumes more than the paper's own hypotheses.

Not formalized:

- The remark after Theorem 9.1, that the LWE cipher is so weak that the program's rare errors are essential. The front page and Section 3.3 say this too. No theorem uses it, and its proof is a key-recovery attack that the paper only sketches.
- The extension of Corollary 8.3 to subexponential reductions.
- The model of Section 7 in which any party may create new lists of round permutations. Lean fixes an ideal compiler as one oracle, with one list for each security parameter, and the main theorem applies to that.
- The rest of Remark 5.7, Remarks 5.8 and 8.9, the unbreakable program of Section 3.1, and the sentence of Section 3.4 that obfuscation works if any error-free compiler does.

## How it differs from the paper

- The public string `W` is evaluated by polynomial-time algorithms, while the paper puts circuits in it. The inverse polynomial `δ` is `1 / t ^ d`.
- Parties have only fair coins, and the sampling errors that the paper ignores are counted. Bob's choice of table and bit does not have the paper's exact probabilities, which costs a polynomial factor. He publishes the later tables in his first message.
- A statement that only says a protocol exists could meet the count of `2L + 1` messages by rescaling `t`, if `L` is at least a root of `t`. The steps `keyAgreement_isKeyAgreement` and `Transfer.isTransfer` are about the paper's protocols, whose definitions fix the count.
- The XOR lemma has a shorter proof than that of Appendix A.
- Corollaries 8.1 and 8.3 are stated through oracles, with no syntax for reductions. To get the usual form, observe that a polynomial-time reduction which runs a polynomial-time adversary is itself a polynomial-time machine (`ReductionsCanRunAdversaries`).
- For the protocols in the model of Section 7 and after Corollary 8.3, the paper counts only the adversary's queries. In Lean the adversary runs in polynomial time and has one more oracle, which is arbitrary but fixed before the others. Such an oracle can stand for unlimited time, if the queries and coins are polynomially many (`UnlimitedTimeIsAnOracle`).
- The oblivious transfer after Corollary 8.3 uses `f` itself as the pseudorandom generator. In Lean the sender speaks first, so the two messages of this oblivious transfer follow an empty one.
- The adversary in the obfuscation game of Theorem 8.2 has two stages. The first passes on a state of polynomial length, and the second may also read its coins.
- In the proof of that theorem, compactness replaces the Borel–Cantelli lemma, and an unspecified polynomial replaces the cube in Lemmas 8.5 and 8.6. The helper oracle runs Eve's strategy, where the paper's describes it, so Eve needs only polynomial time.
- The proof of Theorem 8.2(b) stops the generator after polynomially many steps. Lean stops nothing: its oracle machines keep to a polynomial bound whatever the answers, and the helper takes only machines with such a bound (`exists_design`). `Eval` recurses on the length of its query, and `answersOf_eq` is the paper's equation for it.
- A Gaussian of "width `t`" has density proportional to `exp(-x²/2t²)`. Theorem 9.1 is also proved for every small noise that can be sampled.

[project.json](project.json) lists the theorems that the kernel replays against their statements. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

To check these proofs, run `python3 check.py pke-from-white-box-key-hiding` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
