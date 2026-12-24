# Unconditional key agreement at a concrete size, in Lean

Both theorems of the paper's introduction and its theorem on bisections are proved in Lean 4.34.1 with Mathlib, with the printed constants and no hypotheses. Each of the four steps that the paper leaves to programs has a counterpart that Lean's kernel checks.

| Paper | Statement | What it says |
|:-|:-|:-|
| Theorem 1.1 | `KeyAgreementWithGap` | Protocols printed in polynomial time have gap 1.07 from size 2⁴³, 1.156 from 2⁵⁰ and 1.25 from 2⁸⁷. |
| Theorem 1.2 | `CircuitLowerBound` | A written-out function in P is hard on average for 5N gates from length 2⁶⁵, and for 4.7N from 2⁴⁴. |
| Theorem 19.1 | `ExplicitBisections` | Every cubic multigraph has a bisection of width at most 0.13N + 2500√N, 0.1242N + 3.8·10⁶√N and 0.123N + 5.1·10⁸√N. |
| | `LargeCircuitsLearnTheKey` | A check on the model: the transcript of any protocol that never fails determines its key. |

**To trust this,** read `ConcreteGap/Definitions.lean` and `Statements.lean`, about 160 lines. They take real numbers and polynomials from Mathlib, and circuits, polynomial time, finite probability and multigraphs from the shared library. The parties are a list of gates (`Gates`) and Eve is a function with a small circuit (`HasCirc`); the library's `hasCirc_iff_gates` shows that the two count alike. `Sanity.lean` shows what the definitions reject: a protocol whose coins are all public has no gap above 1, two parties that each keep a private bit as their key do not agree, and the parity is not hard on average for N gates.

**The check** takes three processor hours and 3 GB of disk to compile the proofs. It then replays them in three parts. The part on the definitions takes a minute, and each of the other two needs about 80 minutes and 5 GB of memory. Most of this goes to the four computations in `Cut/Runs`. Their large tables are made by the interpreter (`Cut/Certificate/Tools.lean`), which is not trusted: the kernel checks them, with its built-in arithmetic on large numbers.

## The proof

Start from `Main.lean`. Two short definitions divide the argument: `RandomCuts` in `Cut/Defs.lean` is all that is used about graphs, and `SmallCircuitsTakeTurns` in `Halves/Defs.lean` is all that is used about Eve.

| Step | Paper | Folder | Theorem |
|:-|:-|:-|:-|
| The transcript is nearly uniform | §8, Lemma 8.8 | `Protocol` | `close_transcript` |
| The parties' circuit and its size | §9, Lemma 9.1 | `Circuit` | `Family.implemented` |
| One stage extracts a seed | §10, Proposition 10.9 | `Extraction` | `stage_extracts` |
| Halves that take turns miss the key | §12, Theorem 12.3 | `Chain` | `secure_of_turns` |
| Every small circuit takes turns | §§11–13, Theorem 13.4 | `Halves` | `Criterion.smallCircuitsTakeTurns` |
| The numbers | §14, Proposition 14.1 | `Parameters` | `Range.Passes.gapOn`, `Large.gapOn` |
| The hard function | §14, in place of Definition 14.2 | `HardFunction` | `LinearChain.pr_guess_le`, `Criterion.Covers.hardOnAverage` |
| Three gates hold two bits | §15, Lemma 12.1 | `Halves/Subfunctions` | `ncard_subfunctions_le` |
| The random cut | §§16–18, Theorem 13.1 | `Cut` | `randomCuts_of_rule`, `randomCuts_depth8`, … |

The Lean theorems play the parts of these statements, with their own constants.

## Where Lean and the paper differ

- **The protocol is a close variant of the paper's.** At size 2⁴³ it has the same 253 GB, 4.34 and 4.65 (`at_first_size`), but 19 stages in place of 20. Each unit is a single row, and Alice draws the extra bits of a position herself. Bob draws his order differently, a switch is used up once a visit has reached it, and the compacted symbols come in a different order. Two of its three codes (one with longer formulas than Definition 8.1 allows) and all its parameters and fields are its own. It also has its own circuit with its count (`Circuit/Cost.lean`, instead of formula (9.1)) and its own rules for the cut. The check therefore does not cover the paper's tables or the programs in `code`.
- **"Explicit."** A polynomial-time algorithm may hold any finite table, so at one size `KeyAgreementWithGap` says only that a protocol exists. More is proved: the messages and the key are formulas (`Protocol/Conversation.lean`, `Order.lean` and `Defs.lean`, and `Extraction/Defs.lean`) in `parameters n`, which are tables below 2¹⁴⁰ and formulas above. Every family of circuits of size at most n that compute them from uniform coins and show nothing else has the gaps (`IsImplementation.hasGaps`). That such circuits are printed in polynomial time is `exists_implementation`. No bound on the polynomial is stated, and the printer in the proof holds enormous tables for the finite ranges, which end at 2¹⁹⁶⁸³.
- **The hard function is a simpler one.** The paper uses a bit of its key (Definition 14.2). Lean iterates a polynomial whose coefficients are the input, which takes ten lines to define.
- **Some steps take another route,** as the opening comments of their files explain. Small boxes replace the kernel of §11. The numerical criterion takes the stages in pairs and is not that of Theorem 13.4. The count of subfunctions has another proof and the exponent 0.667 in place of 2/3. Theorem 13.1 is proved for rows 1, 2, 4 and 5 of Table 4, with c and Λ rounded up and without the bound on the variance in (c), and the Gaussian isoperimetric inequality is proved and not cited.

**Not formalized:** the other 16 gaps of Table 2; Theorem 7.5 for the paper's own function, and its bound 4.94N (`more_lower_bounds` has 4.83N and 5.06N for Lean's); the number of messages; and the attacks and limits of §6, among them the circuit with twenty passes and the machine with random access.

To check these proofs, run `python3 check.py unconditional-key-agreement-concrete` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
