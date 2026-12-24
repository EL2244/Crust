# Perfect randomized encodings beyond logarithmic depth, in Lean

This project proves that, for some c > 0, circuits of polynomial size and depth O(log^(1+c) n) have decomposable perfect randomized encodings of polynomial size. It also proves the form of degree 3 and both applications to secure computation. The two results that the paper cites for these are proved too: the local encoding of formulas of Applebaum, Ishai and Kushilevitz (`local_encoding_of_depth`), and the protocol of Ben-Or, Goldwasser and Wigderson for degree 3 (`RandomizedEncoding.exists_protocol`). The project uses Lean 4.34.1 and Mathlib, and assumes nothing beyond Lean's three standard axioms.

## What to read

To trust these results, read [Definitions](RandomizedEncodings/Definitions.lean) and [Statements](RandomizedEncodings/Statements.lean), about 220 lines. Besides Mathlib they use three notions from the shared library: circuits (`Shared.Complexity.Definitions.Circuit`), the distribution `law` of a random variable (`Shared.Probability.Definitions`) and the degree `HasCubeDegreeLE` of a function (`Shared.Algebra.MvPolynomial.Defs`). The three intermediate results need 130 more lines, in [Labels/Definitions](RandomizedEncodings/Labels/Definitions.lean) and [Labels/Statements](RandomizedEncodings/Labels/Statements.lean), and the shared class `Bits` of types whose elements are strings of bits (`Shared.Complexity.Definitions.Bits`). Each statement `FooBar` is proved by the theorem `foo_bar`.

| In the paper | Statement | Proved in |
|-|-|-|
| Theorem 1.1 | `Garbling` | Main |
| Corollary 1.2 | `LocalGarbling` | Main |
| Two parties, one round of oblivious transfers | `OneRoundOfTransfers` | Main |
| Many parties, a constant number of rounds | `ThreeRounds` | Main |
| A wire carries the keys of all its gates (Section 2) | `KeysDouble` | KeysDouble |
| Theorem 7.7, the theorem in steps | `FewSteps` | FewSteps |
| Proposition 8.3, keys for long sums | `LongSums` | Stacking/LongSums |
| Proposition 9.4, long keys grow slowly | `SmallCircuits` | SmallCircuits |

Each of the first four has its own `c`. The smallest of these works for all (`Shallow.mono`), and the same encoding meets both the theorem and the corollary (`one_encoding`).

The definitions are tested, mostly in [Examples](RandomizedEncodings/Examples.lean).

- Encodings. Parity meets the hypothesis. Sending the output or the input in the clear does not meet the conclusion, and the bounds on degree, locality and depth exclude a long AND (`plainAll_not_local`).
- Protocols. Handing over an input is correct but not secure (`openTransfers_not_secure`, `broadcast_not_secure`). Comparing two strings of n bits takes n transfers (`equality_needs_transfers`), and three parties cannot securely compute an AND in one round (`one_round_not_secure`). The final view holds every message received (`Protocol.view_message`).
- Labels. The encodings of Section 7 are private (`LabelEncoding.hides`), and their notion of depth agrees with that of circuits (`HasDepth.inSizeDepth`, `HasSizeDepth.hasDepth`). A label of x + y takes two labels of x and y (`xor_replaceable`). On N wires, a key for their sum has rate N however long it is (`LabelEncoding.sum_of_wires`). A step leads only to predicates that determine the old ones (`HasStep.determines`).
- Hypotheses. The table for XOR attains the bound of `KeysDouble` (`xor_table`), and Reed–Muller codes meet the hypothesis of `LongSums` (`exists_code`).

## How the statements compare with the paper's

As in the paper, everything is non-uniform, "perfect" means perfectly correct and perfectly private, and the parties follow the protocol. The curious minority is fixed in advance, and each minority has its own simulator.

The statements go a little beyond the paper. A function may have many outputs, privacy comes with a simulator of polynomial size, 0.01 can be any δ > 0, and there are three rounds. A family of symbols (Definition 8.1) need not be linear, and in Proposition 8.3 ψ is any sum of the predicates that it represents. There the constants 24 and 25 are absorbed in p, and the two parts have separate batch lengths. `KeysDouble` concerns one wire whose gates have unrelated keys; it is not a bound over several layers. The application to key agreement is a result of [note 000078](../../000078-key-agreement-against-log-depth/README.md) and is not proved here.

## The proof

To see the idea, read [Junk/Encoding](RandomizedEncodings/Junk/Encoding.lean) for many terms in the space of one, [Stacking/Cells](RandomizedEncodings/Stacking/Cells.lean) for the stacked tables, and [SmallCircuits/Loop](RandomizedEncodings/SmallCircuits/Loop.lean) for the loop that crosses a layer.

| Folder | What it does | The paper's lemmas |
|-|-|-|
| Calls | Encodings and their rules | 7.3 in Encoding and Rules; 7.4 `lookup_from_labels` |
| Junk | Lays the terms on top of each other, and votes to shrink their junk | 8.2 `reedMuller_represents`; 8.4 `vote_yes`, `vote_no`; 8.5 `polynomials_from_lookups` |
| Stacking | Stacks the tables and hides the state | 8.6 `exists_design`, `nonempty_layout`; 8.7 `exists_meet`, `along_spot_ne_zero`, `unstack_view`; 8.9 `batches_from_labels`; 9.1 `degree_reduction` |
| Fourier | Shifts a table in the Fourier basis | 9.2 `exists_pair`; 9.3 `shifts_from_lookups` |
| Filter | Gets a rate far below the degree | 10.4 `exists_digit_filter`; 10.5 `exists_selecting_filter`, `Selects.exists_family`; 10.6 `link_of_middle` |
| Sums | Makes long sums short | 10.1 `functional_as_middle`; 10.2 `nonempty_splitting` |
| Narrowing | Makes a wide circuit narrow | 7.6 `Chain.encodedBy`; 11.2 `crosses_wide` |
| Garbling | Turns the steps into one local encoding | 7.2 `LabelEncoding.exists_coins`; 7.8 `LocalLabels.fresh` |
| Protocols | Computes the encoding securely | `exists_transferProtocol`, `exists_protocol` |

The lemmas in this table do the work of the printed ones, but need not have the same form. Of these, 7.3(e), 7.4, 8.9, 9.3, 10.4 and 10.6 have coarser bounds, and 9.1 makes n, r, log N, d and 1/ε all equal to the same power of two and gives its bounds as unspecified powers of that number. In the following places Lean takes its own route, so it does not check the printed argument. Each file's opening comment says more.

- Theorem 1.1 is proved for the encoding of Corollary 1.2, whose decoder turns out to be shallow enough.
- Lemma 7.4 uses Yao's point-and-permute table.
- Propositions 8.3(b) and 9.1 mask each symbol with a separate coin; the paper instead adds a random codeword.
- Lemma 8.5 uses a plain vote with a low threshold.
- Lemma 8.6 takes the design of least total overlap. The same design replaces the argument about rank in Lemma 10.4.
- Lemma 9.2 covers the junk for both guesses of v, and needs no random matrix.
- Lemma 10.3 is avoided, by keeping the values in the large field.
- The recursion of Section 11 is over Boolean formulas, with different parameters.

To check these proofs, run `python3 check.py perfect-encodings-beyond-log-depth` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
