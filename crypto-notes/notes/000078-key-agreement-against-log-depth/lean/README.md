# Key agreement against logarithmic depth, in Lean

This project proves that if NC ≠ NC¹, then a conversation of total depth O(log n) agrees on a bit that is hidden from every eavesdropper of logarithmic depth, at infinitely many sizes. It also proves the reduction behind this and the attack in depth O(log^1.01 n). The puzzle, the exchange "guess or ask" and the encoding of affine messages have statements of their own. Nothing is assumed beyond Lean's three standard axioms.

It uses Lean 4.34.1, Mathlib and the library `shared`. The results of the companion note come from its project, `perfect-encodings-beyond-log-depth`.

## What to read

To trust the main theorem, read [Definitions](LogDepthKeys/Definitions.lean) and [Statements](LogDepthKeys/Statements.lean), about 190 lines. From the shared library they use circuits and the classes `NC k` (`Shared.Complexity.Definitions`), and finite distributions with statistical distance (`Law`, `law` and `Close` in `Shared.Probability.Definitions`). The other results have short files of their own. Those on classes also need [Classes/Definitions](LogDepthKeys/Classes/Definitions.lean), and the shared library's branching programs and `majority` (one line of `Shared.Complexity.Circuit.Majority`). Context-free languages are Mathlib's. Each statement `FooBar` is proved by the theorem `foo_bar`.

| In the paper | Statement | Stated in |
|-|-|-|
| Theorem 1.1, key agreement | `KeyAgreement` | [Statements](LogDepthKeys/Statements.lean) |
| Theorem 6.1, from the worst case to the average case | `Reduction` | Statements |
| Section 2 and Remark 9.4, the puzzle | `Puzzle`, `PuzzleReduction` | [Puzzle/Statement](LogDepthKeys/Puzzle/Statement.lean) |
| Sections 3.1 and 3.2, guess or ask for one bit | `GuessOrAsk` | [Protocol/Statement](LogDepthKeys/Protocol/Statement.lean) |
| Theorem 7.8 and Corollary 7.9 (a), sums that nobody adds | `AffineMessages` | [Affine/Statement](LogDepthKeys/Affine/Statement.lean) |
| Theorem 6.2; one protocol for all hard problems (Section 2.1); security at all large sizes (Section 5) | `OtherAssumptions`, `ClosedClasses` | [Classes/Statements](LogDepthKeys/Classes/Statements.lean) |
| A function that is only just too deep (Section 2.1) | `JustTooDeep` | Classes/Statements |
| The assumption follows from ⊕L/poly ⊄ NC¹ | `WeakerAssumption` | Classes/Statements |
| A hard context-free language would do | `ContextFreeExample`, `ContextFreeAnyAlphabet` | Classes/Statements |
| The protocol is broken if NC = NC¹ | `BrokenByCollapse` | Classes/Statements |

The definitions are tested. The parties can communicate only through the transcript (`NoSideChannel`), and no protocol is secure against unbounded depth (`UnboundedEavesdropperWins`). The classes satisfy the textbook inclusions (`Family.inclusions`), and NCᵏ for families agrees with the library's NCᵏ for languages (`mem_NC_iff`).

[Sanity](LogDepthKeys/Sanity.lean) checks how the definitions behave on other objects. Coins do not help an eavesdropper, and neither does guessing wrong. ⊕L/poly is the class of polynomial-size determinants whose entries are input bits or constants. A key sent in the clear meets Theorem 1.1 if and only if NC = NC¹, and always fails `HandlesAllCases`. A key that is never shared is hidden, but has error at least 1/2. A chain of one link is not a puzzle if NC ≠ NC¹. Broken exchanges and encodings fail their statements.

## How the statements compare with the paper's

The model is the same as in the paper: everything is non-uniform, and the eavesdropper only listens. Theorems 1.1 and 6.1 keep the paper's exponents 0.01 and 1.01, and Theorem 7.8 keeps 1/50 and 5. Each statement has its own constant c, where the paper has one. Since each stays true when its c is lowered, the smallest c does for all of them, but no Lean statement says so. `KeyAgreement` and `Puzzle` say only that a construction exists. `HandlesAllCases.reduces`, which is part of `OtherAssumptions`, expresses that the protocol does not depend on the hard problem.

- **A little stronger in places.** The depth of a protocol is its parallel time when each message must be sent whole, which is at least the paper's measure (`DepthOfJointCircuit`). Its size also counts the bits sent. The error n^(−Ω(log n)) is n^(−(log n)/2). The encoded messages of Theorem 7.8 are over F₂.
- **Not stated.** The remarks on TC⁰ truth-table reductions and on log n = 2^1000, and the remark that this construction needs a growing number of messages (though `exists_protocol_of_chain` bounds the attack by O(log n) for each message).

## The proof

[Main](LogDepthKeys/Main.lean) puts the steps together. To see the idea, read [Puzzle/Backwards](LogDepthKeys/Puzzle/Backwards.lean) for the puzzle made backwards, [Protocol/Exchange](LogDepthKeys/Protocol/Exchange.lean) for guess or ask, [Protocol/Stages](LogDepthKeys/Protocol/Stages.lean) for the protocol, and [Affine/Gates](LogDepthKeys/Affine/Gates.lean) for the sums that decode themselves.

| Folder | What it does | The paper's statements |
|-|-|-|
| Circuits | Depth, size, and the joint circuit of a conversation | |
| Programs | Parity branching programs and their matrices | 7.1 in Matrix; 7.2 `HasDepth.hasProgram` with `HasProgram.trans`, `hasProgram_solvable` |
| Chain, Companion | The chain of decoders, and all else that is taken from the companion | 7.4 `IsLink.of_encoding`; 7.7 `short_chains`, from the companion's `few_steps`; 10.1 `isMiddle_linear`; 10.2 `exists_high_digits` |
| Puzzle | One party makes the puzzle | 9.4 `PuzzleReduction.puzzle` |
| Protocol | Two parties make it together | 7.9 (b) `affine_in_first`, (c) `hasProgram_plain`; 8.1 `Exchange.messages`; 8.2 `Exchange.ideal_eq_backwards`; 8.3 `exists_plain`; 8.4 `exists_final` |
| Affine | Many affine messages in the depth of one | 7.5 and 11.1 in Replacement; 7.9 (b) `AffineEncoding.hides`; 10.3 `middleRate_one_digit`; 11.2 `exists_code_hasDiscount`; 11.3 `DiscountCode.gate`; 11.4 `DecodedBy.wires`, `DiscountCode.selfDecoding` |
| Security | An eavesdropper would flatten all of NC | 9.1 `Disguises.isMajorityOf`; 9.2 `exists_universal`; 9.3 `Collapses.all`, `separation_iff` |
| Classes | Other eavesdroppers and other assumptions | 6.2 `DisguisesAll.infinitelyOftenSecure` |

The lemmas in this table do the work of the printed ones, but need not have the same form. At the places listed below, the Lean proof argues differently, so it does not check the paper's argument there. The comment at the head of each file gives details.

- Here the three parts of Theorem 6.1 are invariants, carried from one stage to the next. Each string is itself sent by votes, as in Part I, and a move is the number of ones among some coins, modulo 3. A plain message is shown to be affine in all the earlier ones (`exists_plain`); in the paper, it is affine in the one before.
- Here the program of Lemma 7.2 (b) finds a solution of the system, and the determinant's program comes from a recurrence without division.
- Here Section 10 uses binary digits, so Lemma 10.3 needs no trace to a subfield.
- Here Section 11 has fewer blocks of variables and deeper weights. Within one block, the weights of Lemma 11.2 are found by solving a linear system. Decoding circuits have a single kind of gate, so their depth replaces the four parameters of Lemma 11.4.

To check these proofs, run `python3 check.py key-agreement-against-log-depth` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
