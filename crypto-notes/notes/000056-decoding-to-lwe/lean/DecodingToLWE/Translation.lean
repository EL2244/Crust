import DecodingToLWE.Translation.ExpDecoding
import DecodingToLWE.Translation.LPN
import DecodingToLWE.Translation.SubsetSum

/-! # Between the statements and their working forms

The statements speak of circuits, real exponents and regular vectors. The reductions of Sections 7 to 11.1 speak of programs,
integer exponents and lists of equal length. A name that ends in `ForPrograms` is such a working form. This folder translates, by
means of `Attackers.lean` and Lemma 7.1, and contains no other idea.

| Statement | Its working form is in | The translation is in |
|-|-|-|
| All-Weights, Polylog-Decoding | `Assumptions` | `Decoding` |
| Exp-Decoding | `LongLists/FromExpDecoding/TinyProblems` | `ExpDecoding` |
| All-Rates-LPN | `Stages` | `LPN` |
| Binary-Lists, Long-Lists, Short-Lists | `Stages` | `SubsetSum` |
| a regular secret | `Preliminaries/Problems` | `RegularVectors`, `LongerBlocks`, `RegularSecrets` |

Some sections then use a local shorthand (`HardAt`, `IsHard`, `ForPolynomials`). Each is the paper's "hard", in a security
parameter that suits that section. -/
