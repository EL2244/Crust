import TriangleKeys.Models.Circuits.Comparison
import TriangleKeys.Models.LowerBounds
import TriangleKeys.Sanity.Field
import TriangleKeys.Sanity.Games
import TriangleKeys.Sanity.Parties
import TriangleKeys.Sanity.Powers
import TriangleKeys.Sanity.Writing
import TriangleKeys.Triangles.Detection
import TriangleKeys.Triangles.UnequalBlocks

/-!
# The definitions mean what they should

* `field_of_values`: `𝕂` is the paper's field.
* `number_fin`, `inOrder_fin`: numbers are written in binary, and tables in the order of their indices.
* `problems_written_faithfully`, `tables_written_faithfully`, `addresses_written_faithfully`, `protocols_written_faithfully`:
  the writing of inputs and outputs hides nothing.
* `Works.exact_protocol`: the parties' algorithms, with their negligible errors, are as secure as the protocol.
* `Withstands.powers_of_two`, `OneWay.powers_of_two`: security of Construction 2.1 in terms of all sides gives security in terms
  of the powers of two.
* `needs_triangles`, `le_of_implemented`: the models charge for reading the input and for producing randomness.
* `Needs.le_ω`: the hypothesis on triangles, which is true below 2, is false above `ω`.
* `sendsKey_works`, `sendsKey_not_withstands`, `sendsKey_not_encryptsManyBits`, `keepsKey_withstands`, `keepsKey_not_works`,
  `not_oneWay`: a protocol that gives its key away, or in which the parties do not agree, fails the game that it should fail.
* `unequalBlocks_hasExponents`: a family of layouts has the costs that Corollary 8.10 asks for, in every model.
* `add_le_bilinearExponent`, `bilinearExponent_one`: `ω(a, b, c)` is at least `a + b`, and `ω(1, 1, 1)` is the usual exponent.
* `hasCost_circuits_iff`, `HasCost.of_explicit`: the cost of a circuit is the shared library's size, plus the number of coins, and
  explicit circuits are circuits.
-/
