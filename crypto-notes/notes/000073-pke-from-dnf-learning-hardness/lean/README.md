# The Lean proof

If DNF formulas are hard to learn from uniform examples, then public-key encryption exists. In Lean, with m = log N:

    def EncryptionFromDnf : Prop :=
      ∀ ε : ℝ, 0 < ε → HardToLearn dnfs uniformOnly (fun m => (m : ℝ) ^ ε) → ∀ β < 1 + ε, PKE β

The paper's three main theorems are proved as printed, down to the running time of the schemes: this one (1.1), the one for narrow formulas under all distributions (4.1, `EncryptionFromNarrowDnf`), and the one for juntas (4.2, `EncryptionFromJuntas`). So are the cases of decision trees and of juntas on log N variables. As in the paper, the schemes encrypt one bit. Nothing is assumed from the literature or from our other notes. What the proofs need from them is either proved here or imported with its proof. The project uses Lean 4.34.1 and Mathlib.

**To know what is proved,** read `LearningDnf/Definitions.lean` and `LearningDnf/Statements.lean`, and the two short files `BlockCiphers/Standard/Learning.lean` and `Encryption.lean` of the project `block-ciphers` (in the shared Lean folder), which define a learner and `PKE β`. That is about 160 lines. Beyond Mathlib they use the shared library's definitions of finite distributions, circuits, DNF formulas, decision trees, polynomial time and encryption, about 900 lines more. The last three statements test the definitions: trying all short terms is a learner in our sense (of size N^O(log N) for DNF formulas and N^O(K) for K-juntas), a learner cannot depend on the function, and the conclusions include the usual notions of security. `Sanity.lean` adds examples: functions inside and outside the classes, a class that is hard at the sizes of the theorems (all functions, for want of examples), schemes that fail the conclusions, and a proof that the conclusions give key agreement and one-way functions (for β > 1). It also shows that the hypotheses fail when ε or δ is above 1, so the theorems have content only for ε, δ ≤ 1, and that for juntas hardness under one distribution for each K and N is enough.

## Finding your way in

`Main.lean` puts the theorems together in a page. `OneTerm.lean` has the paper's idea, and can be read with the definitions in `Background/Basic.lean`, `Labels/Defs.lean` and `LookupGenerator.lean` beside it. Most of the files below have their details in a folder of the same name.

| In the paper | File | Theorems |
|:-|:-|:-|
| Labels that look random (8.1) | `Labels` | `labels_of_uniform`, `labels_of_all`, `hard_juntas` |
| A useful term (8.2) | `Labels/Draws`, `Labels` | `draw_of_labels`, `smooth_draws`, `draws` |
| From OR to XOR (equation 2.1, Lemma 8.3) | `OneTerm` | `read_send`, `generators_of_draws` |
| The hint problem, by noisy parities (9.1, 9.2) | `NoisyParities` | `hint_of_noisy_parities`, `hint_of_smooth_draws` |
| A solver for the hint problem can search (in place of 9.3 and 11.4) | `Equations` | `hint_of_counting` |
| The hint problem, by searching for a term (9.4) | `SearchForTerm` | `hint_of_draws` |
| The identity (10.1, 10.2) | `Identity` | `identities_for_many_lookups`, `exact_referees` |
| From one key to many (10.3) | `ManyKeys` | `many_keys` |
| Encryption from a lookup generator (7.5) | `Encryption`, `Main` | `encryption_of_generators`, `pke_of_generators` |
| The hint problem, by searching for a junta (11.6) | `SearchForJunta` | `hints_of_juntas` |
| The scheme for juntas, with its combiner (11.7) | `Juntas` | `encryption_of_hard_juntas`, `passive_encryption_of_settings` |

The scheme itself comes from the project `pke-from-three-xors`, and the nesting of searches from `pke-from-worst-case-mcsp` and `block-ciphers`. Like those projects, the proofs work with the library Foundations (project `common`) and with bits in the field of two elements. `Learning/Translation.lean`, `Juntas/Translation.lean` and `pke_of_generators` connect them to the statements, so none of that has to be trusted.

## How it differs from the paper

The paper takes all probabilities to be rational. In Lean a learner is a uniform member of a finite family of circuits, which is the same thing, but "all distributions" allows real probabilities. That makes no difference, since the error is continuous in the distribution (`CanLearn.of_rational`).

The formal proof follows the paper's plan, but its lemmas are variants with other constants. It verifies the theorems, and not each line of the printed proofs. The opening comments of the files give the details.

- Boosting is analyzed in expectation and stops at a random round. It may multiply the probability of a point by O(NL), where the paper has 4N.
- The reduction to noisy parities makes one random guess and bounds a second moment, where the paper tries all guesses.
- One theorem on equations in lookups replaces Theorems 9.3 and 11.4 and Lemma 11.5. These three are not proved as printed, and no cliques appear.
- The main part of the identity is a short sum of lookups, not a single one. In this form one construction of many keys serves both DNF formulas and juntas.
- That construction draws its instances of the hint problem from a hard distribution, and it uses a simpler sharing than Lemma 10.4.
- The combiner runs only the settings (W, j) = (2^s, 4s), and for each polynomial size it asks for infinitely many settings that are secure at all large scales, where Lemma 11.7 asks for one triple at each t.

Sections 5 and 6 are discussion and are not formalized. This includes the sketch of a simpler scheme from parity plus majority.

To check these proofs, run `python3 check.py pke-from-dnf-learning-hardness` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
